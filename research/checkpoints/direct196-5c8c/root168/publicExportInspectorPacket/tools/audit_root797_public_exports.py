"""Inspect nine pinned PUBLIC_EXPORT transports without executing any proof.

These manifests name members of original public exports, not arbitrary checkout
paths. The only receipt alias is public/LEAN_VERIFICATION.redacted.json to the
observed flat file. Admitted objects are rehashed from exact ordered Base64 parts.
Historical failed/diagnostic receipts remain zero-admission records. This module
does not replay proofs, admit modules, fetch data, write files, or alter the
generic repository-manifest checks. The production dispatcher accepts only the
literal bindings below; unknown PUBLIC_EXPORT instances of this schema fail.
"""
import base64
import binascii
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat

SCHEMA = "p196-public-admitted-evidence-v1"
OBSERVED_COMMIT = "65521c1032c7b0bd1d9aafb038c76923264d5cab"
MAX_METADATA_BYTES = 1 << 20
MAX_EXPORT_BYTES = 16 << 20
MAX_OBJECT_BYTES = 8 << 20
MAX_PART_BYTES = 262144
MAX_PARTS = 64
PIN_KEYS = ("bytes", "sha256", "git_blob_sha1")
LEAF_KINDS = ["compile", "default_replay", "full_literal_audit"]
ADMITTED_ROLES = ["complete_public_receipt", "compile_log",
                  "default_replay_log", "full_literal_audit_log",
                  "admitted_leaf_object"]
ADMISSION_STATUS = "ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"
INTAKE_STATUS = "PASS_ROOT_INDEPENDENT_ACTUAL_RECEIPT_AND_OUTPUT_BINDINGS"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + str(key))
        result[key] = value
    return result


def bad_constant(value):
    raise ValueError("Non-finite JSON value: " + value)


def parse(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                      parse_constant=bad_constant)


def digest(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(
                b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def pin_fields(pin, maximum=MAX_EXPORT_BYTES):
    require(isinstance(pin, dict), "Expected an identity descriptor")
    require(type(pin.get("bytes")) is int and 0 <= pin["bytes"] <= maximum,
            "Missing or out-of-bound exact byte count")
    require(isinstance(pin.get("sha256"), str) and
            re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None,
            "Missing or malformed SHA256")
    require(isinstance(pin.get("git_blob_sha1"), str) and
            re.fullmatch(r"[0-9a-f]{40}", pin["git_blob_sha1"]) is not None,
            "Missing or malformed Git blob identity")
    return {key: pin[key] for key in PIN_KEYS}


def same_pin(left, right):
    return pin_fields(left) == pin_fields(right)


def safe_path(name):
    require(isinstance(name, str) and name and "\\" not in name
            and "\0" not in name, "Unsafe or empty path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and p.as_posix() == name
            and all(part not in ("", ".", "..") for part in name.split("/")),
            "Noncanonical or escaping relative path: " + name)
    return p


def read_exact(root, name, pin, maximum=MAX_EXPORT_BYTES):
    expected = pin_fields(pin, maximum)
    relative = safe_path(name)
    path = root
    for index, component in enumerate(relative.parts):
        path = path / component
        info = path.lstat()
        require(not stat.S_ISLNK(info.st_mode), "Symlink custody path: " + name)
        if index + 1 < len(relative.parts):
            require(stat.S_ISDIR(info.st_mode), "Non-directory custody parent: " + name)
        else:
            require(stat.S_ISREG(info.st_mode) and not (info.st_mode & 0o111),
                    "Missing regular Git mode 100644 member: " + name)
            require(info.st_size == expected["bytes"], "Exact size differs: " + name)
    require(path.resolve() == path, "Resolved custody path differs: " + name)
    with path.open("rb") as stream:
        raw = stream.read(expected["bytes"] + 1)
    require(digest(raw) == expected, "Exact member identity differs: " + name)
    return raw


def wire_identity(value):
    raw = json.dumps(value, sort_keys=True, separators=(",", ":"),
                     ensure_ascii=False, allow_nan=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def validate_manifest(value, binding):
    require(isinstance(value, dict) and value["schema"] == SCHEMA,
            "Unsupported public-export schema")
    require(binding["kind"] in ("admitted", "failed", "diagnostic"),
            "Unsupported fixed custody disposition")
    module = binding["module"]
    require(isinstance(module, str) and
            re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module) is not None,
            "Invalid fixed target module")
    admitted = binding["kind"] == "admitted"
    expected_modules = [module] if admitted else []
    require(value["target_order"] == [module] and
            value["admitted_modules"] == expected_modules and
            value["provider_file_exports"] == 0, "Public export scope differs")
    require(value["raw_chunk_bytes"] == 32768 and
            value["maximum_record_bytes"] == 600000 and
            value["maximum_wire_bundle_bytes"] == MAX_EXPORT_BYTES,
            "Original public transport bounds differ")
    files = value["files"]
    roles = ADMITTED_ROLES if admitted else ["complete_public_receipt"]
    require(isinstance(files, list) and len(files) == value["file_count"] == len(roles),
            "Public member count differs")
    require([f["role"] for f in files] == roles and
            [f["file_index"] for f in files] == list(range(len(files))),
            "Public role or member order differs")
    paths = [f["path"] for f in files]
    require(len(set(paths)) == len(paths), "Duplicate public member path")
    for index, row in enumerate(files):
        safe_path(row["path"])
        pin_fields(row)
        require(row["permissions"] == 0o644 and
                row["module"] == (None if index == 0 else module),
                "Public member mode or target differs")
        require(type(row["chunk_count"]) is int and
                row["chunk_count"] == max(1, (row["bytes"] + 32767) // 32768),
                "Public member chunk count differs")
    require(paths[0] == "public/LEAN_VERIFICATION.redacted.json" and
            same_pin(files[0], value["public_receipt"]) and
            same_pin(files[0], binding["receipt"]),
            "Exact flat receipt mapping differs")
    require(value["public_receipt"]["permissions"] == 0o644 and
            value["original_receipt"]["permissions"] == 0o644,
            "Receipt permissions differ")
    pin_fields(value["original_receipt"])
    require(sum(f["bytes"] for f in files) == value["total_raw_bytes"]
            <= MAX_EXPORT_BYTES and
            sum(f["chunk_count"] for f in files) == value["total_chunks"],
            "Public export byte/chunk totals differ")
    if admitted:
        expected_paths = [
            "public/LEAN_VERIFICATION.redacted.json",
            "logs/01_" + module + "_compile.log",
            "logs/01_" + module + "_default_same_object_replay.log",
            "logs/01_" + module + "_full_literal_audit.log",
            "objects/" + module + ".olean"]
        require(paths == expected_paths, "Exact logical export paths differ")
    require(wire_identity(value) == binding["canonical_wire_sha256"],
            "Canonical wire-manifest identity differs")
    return files


def validate_receipt(receipt, binding, value):
    module = binding["module"]
    admitted = binding["kind"] == "admitted"
    require(receipt["schema"] == binding["receipt_schema"] and
            receipt["status"] == binding["receipt_status"],
            "Original receipt schema or status differs")
    require(receipt["target_order"] == [module] and
            receipt["accepted_modules"] == value["admitted_modules"] and
            isinstance(receipt["modules"], list) and len(receipt["modules"]) == 1,
            "Original receipt target/admission scope differs")
    item = receipt["modules"][0]
    require(item["module"] == module and item["accepted"] is admitted and
            item["status"] == binding["item_status"] and item["stage_offset"] == 2,
            "Original component result differs")
    require(item["source_query_count"] == binding["source_queries"] and
            item["full_audit_query_count"] == binding["audit_queries"] and
            item["full_literal_declarations"] == binding["literal_declarations"],
            "Original full-query or literal counts differ")
    github = receipt["github"]
    require(github["GITHUB_REPOSITORY"] == "taco-jpg/p196-algorithm" and
            github["GITHUB_REF_NAME"] == "main" and
            github["GITHUB_RUN_ID"] == str(binding["original_run_id"]) and
            github["GITHUB_RUN_ATTEMPT"] == "1" and
            github["GITHUB_SHA"] == binding["original_head"],
            "Original receipt run/head identity differs")
    for key in ("accepted_source_recompilations_started",
                "accepted_provider_replays_started",
                "accepted_provider_stage_reruns_started",
                "provider_reconstruction_attempts"):
        require(type(receipt[key]) is int and receipt[key] == 0,
                "Original provider nonexecution boundary differs: " + key)
    require(receipt["provider_verification_is_repeated"] is False and
            receipt["runtime_inputs_unchanged"] is True and
            receipt["final_input_integrity_errors"] == [],
            "Original input integrity boundary differs")
    stages = receipt["stages"]
    require(isinstance(stages, list) and
            [s["kind"] for s in stages[:2]] == ["unpack", "build_checker"],
            "Original setup/leaf stage separation differs")
    return item, stages[2:]


def decode_object(root, prefix, module, obj, exported, read):
    require(obj["encoding"] == "base64" and obj["permissions"] == 0o644 and
            same_pin(obj, exported), "Admitted raw-object identity differs")
    pin_fields(obj, MAX_OBJECT_BYTES)
    parts = obj["parts"]
    require(isinstance(parts, list) and 1 <= len(parts) <= MAX_PARTS,
            "Missing or excessive object parts")
    require([p["order"] for p in parts] == list(range(1, len(parts) + 1)),
            "Object part order differs")
    expected_length = 4 * ((obj["bytes"] + 2) // 3)
    require(sum(p["bytes"] for p in parts) == expected_length,
            "Encoded/raw object length relation differs")
    encoded = []
    for index, part in enumerate(parts, 1):
        expected_path = prefix + "objects/" + module + "/part-%04d.b64.txt" % index
        require(part["path"] == expected_path and part["mode"] == "100644",
                "Object part path or Git mode differs")
        size = part["bytes"]
        require(type(size) is int and 0 < size <= MAX_PART_BYTES and size % 4 == 0
                and (index == len(parts) or size == MAX_PART_BYTES),
                "Object part framing size differs")
        raw = read(part["path"], part, MAX_PART_BYTES)
        require(re.fullmatch(rb"[A-Za-z0-9+/]*={0,2}", raw) is not None and
                (index == len(parts) or b"=" not in raw),
                "Object part is not canonical unwrapped Base64")
        encoded.append(raw)
    joined = b"".join(encoded)
    require(len(joined) == expected_length, "Encoded object length differs")
    decoded = base64.b64decode(joined, validate=True)
    require(base64.b64encode(decoded) == joined and digest(decoded) == pin_fields(obj),
            "Decoded original object identity differs")
    return decoded, len(parts)

# Exact immutable observations; adding a case requires a reviewed code change.
BINDINGS = {
  "research/checkpoints/four-outcome-immediate-matched-contraction-native259repair01-admitted/PUBLIC_EXPORT_MANIFEST.json": {
    "kind": "admitted",
    "module": "OneEightLow111FourOutcomeMatchedContractionCore",
    "manifest": {
      "bytes": 3710,
      "sha256": "504be32aaff6c54a5d4daa6fe19366617d4c99a37a8fc42d61b22ed2f6cb5192",
      "git_blob_sha1": "127809875c0988126c3185540e97491a80c7f45d"
    },
    "receipt": {
      "bytes": 327704,
      "sha256": "925661a8e7dbefb710fb7d61bbb84c878c8656e197c81bcfa102d3e70d8cfada",
      "git_blob_sha1": "abd714920aebabeafb4873a4c106d5b2f0f1cbe9"
    },
    "canonical_wire_sha256": "b49cd34947edb14832d9b2602a1b687df9ab670e97ae1d3b517736bd6dbfb3ef",
    "receipt_schema": "p196-four-outcome-immediate-matched-contraction-native259core-result-v1",
    "receipt_status": "PASS_FOUR_OUTCOME_MATCHED_CONTRACTION_CORE",
    "item_status": "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT",
    "original_run_id": 52705951269,
    "original_head": "99c02e8147a2aa2b7ac40be5603cf91e1f51b013",
    "source_queries": 2,
    "audit_queries": 2,
    "literal_declarations": 1,
    "custody": {
      "ROOT_COMPONENT_ADMISSION.json": {
        "bytes": 11036,
        "sha256": "c0592773c20713e6ae338a6b17e933418ea8526642fa7d3aa02473ec1c210cf1",
        "git_blob_sha1": "7e5cc74dce9b57f7f14d39cd6d46e742ed3c9676"
      },
      "ROOT_INTAKE_CHECKS.json": {
        "bytes": 6029,
        "sha256": "689233086487b3c7f514504f121bc21a8c429604b17b2053d9a0d2ef3af1b32c",
        "git_blob_sha1": "3a44c9c8c652065cbe722576b0d35c6d2ef6daf6"
      }
    },
    "auxiliary": {},
    "accepted_provider_count": 39
  },
  "research/checkpoints/four-outcome-terminal-exclusion-native262-failed/PUBLIC_EXPORT_MANIFEST.json": {
    "kind": "failed",
    "module": "OneEightLow111FourOutcomeTerminalExclusionCore",
    "manifest": {
      "bytes": 1843,
      "sha256": "e7ab342e5920d284a440fd0099646a73838af6f0a97ac2c96f8d844162a5b0f0",
      "git_blob_sha1": "be7dff4c00f885db472624ad21d2734aa8b3457e"
    },
    "receipt": {
      "bytes": 290915,
      "sha256": "1638b1aa09c161387d305be10e5057aed6c0828bf99eec3215fcfd97c59b710f",
      "git_blob_sha1": "80bbd69022c66bcb34e6896476baf36441549654"
    },
    "canonical_wire_sha256": "df257795b6663101c597fc8d076bee7d9fb99cf193625c1d29e2bd0c915664c2",
    "receipt_schema": "p196-four-outcome-terminal-exclusion-native262core-result-v1",
    "receipt_status": "FAILED_PARTIAL_0_ADMITTED",
    "item_status": "FAILED_PARTIAL_COMPONENT_NOT_ACCEPTED",
    "original_run_id": 52708320006,
    "original_head": "513a93275ba6fb8d1cd9058b5e42fe5f8f4d4ec5",
    "source_queries": 2,
    "audit_queries": 2,
    "literal_declarations": 1,
    "custody": {
      "ROOT_ACTUAL_FAILURE.json": {
        "bytes": 3618,
        "sha256": "f5ff371bdfaf9bc77ef025a845f1d257e6e3e7ef6f8099003c28a97b5579de35",
        "git_blob_sha1": "9e68e7a3d78b20ee4a001661dabb11969f5dd25b"
      }
    },
    "auxiliary": {
      "SOURCE_FAILURE.log": {
        "bytes": 3037,
        "sha256": "232b653fe977b7679ab1cdb6d795a43f72549f7919b34d338f564ec788d7c42d",
        "git_blob_sha1": "441ecfc819653a59c75d81875c72792746455dbc"
      }
    }
  },
  "research/checkpoints/four-outcome-terminal-exclusion-native262repair01-admitted/PUBLIC_EXPORT_MANIFEST.json": {
    "kind": "admitted",
    "module": "OneEightLow111FourOutcomeTerminalExclusionCore",
    "manifest": {
      "bytes": 3698,
      "sha256": "625ad716ea8aa3982a248fb1996182b45b111568781fd3b199906a31cbaf9085",
      "git_blob_sha1": "7f50097fc749c798e94db46f2a70435cf395ee7c"
    },
    "receipt": {
      "bytes": 351215,
      "sha256": "0e24418e2570fb9d0146d0ba131f2ca6d81991d33565c6ed61879da68eb59277",
      "git_blob_sha1": "6848a0b70170abcd00ffc35d75072841483ae11e"
    },
    "canonical_wire_sha256": "e4278a46494dd3aaee5b6028e25faccf33e04fc5d8c2383068c2bb27bf0d3247",
    "receipt_schema": "p196-four-outcome-terminal-exclusion-native262core-result-v1",
    "receipt_status": "PASS_FOUR_OUTCOME_TERMINAL_EXCLUSION_CORE",
    "item_status": "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT",
    "original_run_id": 52715838266,
    "original_head": "e58006c810a08b60935381d73f9d767851529fb6",
    "source_queries": 2,
    "audit_queries": 2,
    "literal_declarations": 1,
    "custody": {
      "ROOT_COMPONENT_ADMISSION.json": {
        "bytes": 10449,
        "sha256": "4f28f51882f3f45288879051a85d3d654eab4a68b57fa74c15803189c6149718",
        "git_blob_sha1": "71ca29394bb53f7ff0055cc91b03dfb79b6ccbf3"
      },
      "ROOT_INTAKE_CHECKS.json": {
        "bytes": 6130,
        "sha256": "4e9a2400073de23850fda9a6d6d8e4fbab712a19d67168bbfcacd46f5aa897b0",
        "git_blob_sha1": "00d41f08ff4a8e66996fdd2093398e4704db9bab"
      }
    },
    "auxiliary": {},
    "accepted_provider_count": 40
  },
  "research/checkpoints/global-small-eleven-eighteen-port-native257-admitted/PUBLIC_EXPORT_MANIFEST.json": {
    "kind": "admitted",
    "module": "OneEightLow111GlobalSmallZeroOnePortFilterCore",
    "manifest": {
      "bytes": 3689,
      "sha256": "bda5ac849f8201d612153ada83b58163ab5a5c315b5204930e6c4b56ddd6d51c",
      "git_blob_sha1": "4b61655fd72ae6815cf00308a2adee38cc39617c"
    },
    "receipt": {
      "bytes": 59970,
      "sha256": "606082d72b44d104bd468e914d5ee2ea0717ca5050b44fa04251922461430ce3",
      "git_blob_sha1": "fb473d1551033cefc4148b40312e0a2f2695c344"
    },
    "canonical_wire_sha256": "3117683ab2283643760fa1a2afbb367b75ad6d210f6fabc0daebab73336d0c79",
    "receipt_schema": "p196-global-small-eleven-eighteen-port-native257-result-v1",
    "receipt_status": "PASS_GLOBAL_SMALL_ELEVEN_EIGHTEEN_PORT_CORE",
    "item_status": "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT",
    "original_run_id": 52689058752,
    "original_head": "d8e2627a7531e15e94054fbd5ba1b7e2d6b17bd9",
    "source_queries": 2,
    "audit_queries": 2,
    "literal_declarations": 1,
    "custody": {
      "ROOT_COMPONENT_ADMISSION.json": {
        "bytes": 5637,
        "sha256": "2063491e8e7068b0046f2c8a4fc8770f0cae73dcc2a5ffeaa3285ad03fddea7b",
        "git_blob_sha1": "7233c640576057627902ee76db847747fa8f26d4"
      },
      "ROOT_INTAKE_CHECKS.json": {
        "bytes": 5993,
        "sha256": "6fef8c205229d3b4aca08dae0d759122149c91d4c00b19926b3b72c380d67b30",
        "git_blob_sha1": "3fae4ee8081810da63359fed6ea6f55345d407e5"
      }
    },
    "auxiliary": {},
    "accepted_provider_count": 1
  },
  "research/checkpoints/global-small-four-immediate-exit-attached-native256-admitted/PUBLIC_EXPORT_MANIFEST.json": {
    "kind": "admitted",
    "module": "OneEightLow111GlobalSmallFourImmediateExitAttached",
    "manifest": {
      "bytes": 3737,
      "sha256": "a05194bbef0cc27573c3a20b2e16bd345407ad6c0ecf57df8cf759a900bd32ee",
      "git_blob_sha1": "c9f25643d193f0af4b8885936fbfc2dc39962f07"
    },
    "receipt": {
      "bytes": 423715,
      "sha256": "7dfdeed3de88348d97d6e1cf319e51ab2f553a149d2aedaaff673112b37af4da",
      "git_blob_sha1": "1af4e666dfa8e6e952f31a31e4aa0d8d4b52a0d3"
    },
    "canonical_wire_sha256": "5db6cbf4e16e2e28f86c524e7b26be87aecaf820a5e71d6932fb940fba61f9b9",
    "receipt_schema": "p196-global-small-four-immediate-exit-native256attached-result-v1",
    "receipt_status": "PASS_GLOBAL_SMALL_FOUR_IMMEDIATE_EXIT_ATTACHED",
    "item_status": "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT",
    "original_run_id": 52693175640,
    "original_head": "9386f1a5c59b43114de71b6c9cfdfe9d00824990",
    "source_queries": 2,
    "audit_queries": 2,
    "literal_declarations": 1,
    "custody": {
      "ROOT_COMPONENT_ADMISSION.json": {
        "bytes": 5301,
        "sha256": "7ab99419d935685438ea705a4f5b1effc7e00d742b8bbd76afd9a14adcd30e8b",
        "git_blob_sha1": "b740a203aae3c5f0685d19af5d0881da208a92be"
      },
      "ROOT_INTAKE_CHECKS.json": {
        "bytes": 6088,
        "sha256": "bc582773cd3adba199709d475ca5d67eb69b258313a0eb37c386d9c0d37c73fd",
        "git_blob_sha1": "d700ea9c0ef0d99463a64b3788db563964638f37"
      }
    },
    "auxiliary": {},
    "accepted_provider_count": 52
  },
  "research/checkpoints/global-small-four-immediate-exit-native256repair01-admitted/PUBLIC_EXPORT_MANIFEST.json": {
    "kind": "admitted",
    "module": "OneEightLow111GlobalSmallFourImmediateExitCore",
    "manifest": {
      "bytes": 3698,
      "sha256": "9232f7ec0b04746617c94f27a9b74fa39692b1d476bd54428c23b8d205c3d5f4",
      "git_blob_sha1": "1f8ced08ecc68a81e4517f6188727159b36e8716"
    },
    "receipt": {
      "bytes": 302472,
      "sha256": "fc47573cb83136a0a1e59681493560ffed8579e9254cd7aea7bf760f566e285c",
      "git_blob_sha1": "3e6bb4c7e0c8908c1be896aebbd1c3b263a156d3"
    },
    "canonical_wire_sha256": "3360a01361c9595ed35f30d551c3819b138182e4efaa47d6b046e97ae6093414",
    "receipt_schema": "p196-global-small-four-immediate-exit-native256core-result-v1",
    "receipt_status": "PASS_FOUR_BASE_TWO_EIGHTEEN_RETURN_CORE",
    "item_status": "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT",
    "original_run_id": 52687167169,
    "original_head": "bf629d222ce7f875faf7ca607c8d656373d1feb9",
    "source_queries": 6,
    "audit_queries": 6,
    "literal_declarations": 3,
    "custody": {
      "ROOT_COMPONENT_ADMISSION.json": {
        "bytes": 6221,
        "sha256": "4a79bd0daf26fcf442b25d8d647ff4651ca352a85ec965878d9a1ff7a7e933f5",
        "git_blob_sha1": "0f9829f52225761575abbe365635c302b2310529"
      },
      "ROOT_INTAKE_CHECKS.json": {
        "bytes": 8860,
        "sha256": "489e3392580519d2092bf6d34ce5ec7cb2f6c9311338b103e6bbfbde997ae2d0",
        "git_blob_sha1": "4b94df45d0db2433f233cbfe07305106815c0efe"
      }
    },
    "auxiliary": {},
    "accepted_provider_count": 38
  },
  "research/checkpoints/global-small-mod-five-declaration-diagnostic-native258diag1-result/PUBLIC_EXPORT_MANIFEST.json": {
    "kind": "diagnostic",
    "module": "OneEightLow111GlobalSmallModFiveCore",
    "manifest": {
      "bytes": 1833,
      "sha256": "44e856b37d5e061022829e57d8b53e41b4ce30785932d43d224ddae68257962c",
      "git_blob_sha1": "815eac1f8f3547de9476a0cb28db54b1a9b711ea"
    },
    "receipt": {
      "bytes": 259033,
      "sha256": "5b215561e96136d26734937113075c9eb7bba9ef7e50dd8414367397f4cfa2d7",
      "git_blob_sha1": "49ef5a2d6cb4ed03907f37e183e6080e13a6c942"
    },
    "canonical_wire_sha256": "8cb00bb88e21ca3719d899e04f47cafe8a020f3d551de617215cf73999f6930a",
    "receipt_schema": "p196-global-small-mod-five-declaration-diagnostic258diag1-result-v1",
    "receipt_status": "DIAGNOSTIC_ONLY_FAILED_ZERO_ADMITTED",
    "item_status": "DIAGNOSTIC_COMPILE_FAILED_ZERO_ADMITTED",
    "original_run_id": 52695063397,
    "original_head": "30389778df5fba4e875b599464d1aff5b4ccff69",
    "source_queries": 8,
    "audit_queries": 8,
    "literal_declarations": 4,
    "custody": {
      "ROOT_DIAGNOSTIC_INTAKE.json": {
        "bytes": 2126,
        "sha256": "625cb5553bd690eb27eb288227123d379df7f04500c80a5f858378122efd38c8",
        "git_blob_sha1": "355af2ea1645b716e7c4c9850d57fba4ca2c877e"
      }
    },
    "auxiliary": {
      "DECLARATION_PROGRESS.jsonl": {
        "bytes": 5281,
        "sha256": "ccdc2573677adb5c649909cd7c4143f40e0c698e5753cb5d89084286ed525b63",
        "git_blob_sha1": "1c76940edb14b14ac3d560b16cf940147ceb07a3"
      }
    }
  },
  "research/checkpoints/global-small-mod-five-next-port-native258repair02-admitted/PUBLIC_EXPORT_MANIFEST.json": {
    "kind": "admitted",
    "module": "OneEightLow111GlobalSmallModFiveCore",
    "manifest": {
      "bytes": 3599,
      "sha256": "bd828e0ba6e2c90e3f4bbea63e281bf84dc5ca2bf20470e8b7ff043e706d861e",
      "git_blob_sha1": "d67c0f37d979ed366b24441b2f621712af7f57fb"
    },
    "receipt": {
      "bytes": 307784,
      "sha256": "7b5becffa2b3e4b90be0a0cd04a781deb9e45d8689f69c7c1eaad93df8f4e7e2",
      "git_blob_sha1": "f98e5df2f9869832afe8c353ecb83b5956ec86ea"
    },
    "canonical_wire_sha256": "d74c00cdeb27ba3ad539342fef1064848e070bf62bc3a48165e399c58b581096",
    "receipt_schema": "p196-global-small-mod-five-next-port-native258repair01-result-v1",
    "receipt_status": "PASS_GLOBAL_SMALL_MOD_FIVE_CORE",
    "item_status": "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT",
    "original_run_id": 52700241618,
    "original_head": "10f59597331a806ccfe9f207c65802e5e697b8bb",
    "source_queries": 8,
    "audit_queries": 8,
    "literal_declarations": 4,
    "custody": {
      "ROOT_COMPONENT_ADMISSION.json": {
        "bytes": 8782,
        "sha256": "00015ee0e339726d5e6f7444c6ce32594c8fc546c7690f5e2dc9790c0c901ead",
        "git_blob_sha1": "ef5b8752f0268982193b9a60f374bc793a20ec2a"
      },
      "ROOT_INTAKE_CHECKS.json": {
        "bytes": 10053,
        "sha256": "5bba842e231381dedc376751347564eef07803bf58ceec27211b9362fb17deaf",
        "git_blob_sha1": "6b5cd2f4f4303f20604662ff375fad90ef475631"
      }
    },
    "auxiliary": {},
    "accepted_provider_count": 38
  },
  "research/checkpoints/three-local-first-exit-witnesses-native255repair01-admitted/PUBLIC_EXPORT_MANIFEST.json": {
    "kind": "admitted",
    "module": "OneEightLow111RemainingFirstExitWitnesses",
    "manifest": {
      "bytes": 3647,
      "sha256": "d3e5a3e412b0f9d992544f90cf1f45c798deb89ca10521cdd02b05890387d591",
      "git_blob_sha1": "af88663557e44c4b81adb105e5b8ad5084ed908f"
    },
    "receipt": {
      "bytes": 302393,
      "sha256": "35f21403920f72f59479524a1c697984ecad0b21d558e8f34e1a6127aeb7618a",
      "git_blob_sha1": "8225d00f1d6967c25ce8ebbd7bdbbc69851b520b"
    },
    "canonical_wire_sha256": "cd62a36f80a545804898ee079ebdec941023468eef52eced8079e4c6081bb673",
    "receipt_schema": "p196-three-local-first-exit-witnesses-native255-result-v1",
    "receipt_status": "PASS_FOUR_BASE_TWO_EIGHTEEN_RETURN_CORE",
    "item_status": "PASS_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT",
    "original_run_id": 52688386751,
    "original_head": "d1496ff28f00ff9bc5be006c242ff7fd16f8e9de",
    "source_queries": 6,
    "audit_queries": 6,
    "literal_declarations": 3,
    "custody": {
      "ROOT_COMPONENT_ADMISSION.json": {
        "bytes": 5344,
        "sha256": "f4beeb6f767fd01f92a1a2a4dd62f414a57588720b551ea80160af77febd9b29",
        "git_blob_sha1": "eb68dbece0d6589610a50d4c716dead200b32de3"
      },
      "ROOT_INTAKE_CHECKS.json": {
        "bytes": 8600,
        "sha256": "ac228e1b797c17e38bf9b96a150ed87963cc4fb035fe9354c5a364baf9625392",
        "git_blob_sha1": "df5c1d7e4ad7087ad9de6e94f80b25fb04d88925"
      }
    },
    "auxiliary": {},
    "accepted_provider_count": 38
  }
}


def verify_admitted(root, prefix, value, binding, receipt, item, stages, custody, read):
    admission = custody["ROOT_COMPONENT_ADMISSION.json"]
    intake = custody["ROOT_INTAKE_CHECKS.json"]
    module = binding["module"]
    require(admission["schema"] == "p196-root797-actual-native-component-admission-v1"
            and admission["status"] == ADMISSION_STATUS and admission["module"] == module,
            "Original component admission record differs")
    require(intake["schema"] == "p196-root797-current-native-intake-v1" and
            intake["status"] == INTAKE_STATUS, "Original intake record differs")
    require(same_pin(admission["public_receipt"], value["public_receipt"]) and
            same_pin(admission["original_receipt"], value["original_receipt"]) and
            admission["public_export_manifest_sha256"] == wire_identity(value),
            "Original raw/wire/public receipt binding differs")
    native = admission["native"]
    require(native["run_id"] == binding["original_run_id"] and
            native["head"] == binding["original_head"] and native["run_attempt"] == 1,
            "Original admission run/head differs")
    require([s["kind"] for s in stages] == LEAF_KINDS and
            native["three_stages"] == intake["stage_seconds"] ==
            [{"kind": s["kind"], "seconds": s["stage_elapsed_seconds"]} for s in stages],
            "Original three-stage order or charge binding differs")
    for stage, exported in zip(stages, value["files"][1:4]):
        log = stage["log"]
        require(stage["returncode"] == 0 and stage["protected_unchanged"] is True and
                log["path"] == exported["path"] and
                log["bytes"] == exported["bytes"] and log["sha256"] == exported["sha256"]
                and log["permissions"] == exported["permissions"] == 0o644,
                "Original leaf stage/log correspondence differs")
        read(prefix + exported["path"], exported)
    decoded, part_count = decode_object(
        root, prefix, module, admission["object"], value["files"][4], read)
    require(intake["object"] == value["files"][4] and
            item["compiled_object"]["bytes"] == len(decoded) and
            item["compiled_object"]["sha256"] == digest(decoded)["sha256"] and
            item["compiled_object"]["permissions"] == 0o644,
            "Original receipt/intake raw-object binding differs")
    require(item["source_query_outputs"] == binding["source_queries"] and
            item["audit_query_outputs"] == binding["audit_queries"],
            "Original completed query counts differ")
    counts = intake["counts"]
    require(counts["failed"] == 0 and counts["checks"] == len(intake["checks"]) and
            all(row["pass"] is True for row in intake["checks"]) and
            counts["source_queries"] == binding["source_queries"] and
            counts["audit_queries"] == binding["audit_queries"] and
            counts["leaf_stages"] == 3 and
            counts["accepted_providers"] == binding["accepted_provider_count"],
            "Original intake count or outcome differs")
    current = admission["current_root_intake"]
    require(current["checks"] == counts["checks"] and current["failed"] == 0 and
            current["source_queries"] == counts["source_queries"] and
            current["audit_queries"] == counts["audit_queries"] and
            current["literals"] == binding["literal_declarations"],
            "Original admission/intake count binding differs")
    queries = intake["queries"]
    require([row["kind"] for row in queries] == ["source", "audit"],
            "Original source/audit query order differs")
    for query, exported, count in zip(
            queries, (value["files"][1], value["files"][3]),
            (binding["source_queries"], binding["audit_queries"])):
        require(len(query["events"]) == count and
                same_pin(query["whole_log"], exported),
                "Original complete query-log identity differs")
    require(admission["accepted_providers"] ==
            {"count": binding["accepted_provider_count"], "compile": 0, "replay": 0}
            and len(receipt["restored_accepted_objects"]) == binding["accepted_provider_count"]
            and admission["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"]
            and admission["runtime_integrity"] == "1476_INPUTS_UNCHANGED"
            and admission["conjecture_status"] == intake["full_conjecture"] == "UNRESOLVED",
            "Original qualification or provider-execution boundary differs")
    return {"recorded_original_disposition": admission["status"],
            "recorded_original_leaf_stages": 3, "decoded_objects": 1,
            "decoded_object_bytes": len(decoded), "exact_object_parts": part_count,
            "original_run_id": binding["original_run_id"], "full_conjecture": "UNRESOLVED"}


def verify_rejected(root, prefix, value, binding, receipt, item, stages, custody, read):
    require(value["admitted_modules"] == [] and len(value["files"]) == 1 and
            item["accepted"] is False and "compiled_object" not in item and
            len(stages) == 1 and stages[0]["kind"] == "compile" and
            stages[0]["returncode"] != 0 and stages[0]["protected_unchanged"] is True,
            "Rejected export was changed into an admission or extra stage")
    stage_log = stages[0]["log"]
    if binding["kind"] == "failed":
        record = custody["ROOT_ACTUAL_FAILURE.json"]
        require(record["schema"] == "p196-root797-actual-native-failure-v1" and
                record["status"] == "REJECTED_NO_ADMISSION" and
                record["run"] == binding["original_run_id"] and
                record["head"] == binding["original_head"] and
                record["conjecture_status"] == "UNRESOLVED" and
                all(row["pass"] is True for row in record["checks"]),
                "Original failed custody record differs")
        require(same_pin(record["receipt"], value["public_receipt"]),
                "Original failed public-receipt binding differs")
        pin = record["failed_source_log"]
        require(same_pin(pin, binding["auxiliary"]["SOURCE_FAILURE.log"]) and
                pin["bytes"] == stage_log["bytes"] and pin["sha256"] == stage_log["sha256"],
                "Original failed source-log identity differs")
        read(prefix + "SOURCE_FAILURE.log", pin)
        disposition = record["status"]
    else:
        record = custody["ROOT_DIAGNOSTIC_INTAKE.json"]
        require(record["schema"] == "p196-root797-diagnostic-actual-intake-v1" and
                record["status"] == "EXACT_DIAGNOSTIC_PROGRESS_LOCALIZED_ZERO_ADMISSION"
                and record["checks"] == len(record["rows"]) and
                all(row["pass"] is True for row in record["rows"]) and
                record["conjecture"] == "UNRESOLVED" and
                item["marked_object_reuse_allowed"] is False and
                item["default_replay_status"] == item["full_literal_audit_status"] ==
                "UNRUN_BY_DIAGNOSTIC_POLICY",
                "Original diagnostic zero-admission boundary differs")
        require(stage_log["bytes"] == 0 and
                stage_log["sha256"] == hashlib.sha256(b"").hexdigest(),
                "Original empty diagnostic log binding differs")
        require(same_pin(record["marker"], binding["auxiliary"]["DECLARATION_PROGRESS.jsonl"]),
                "Original diagnostic marker identity differs")
        marker = read(prefix + "DECLARATION_PROGRESS.jsonl", record["marker"])
        lines = marker.splitlines()
        require(lines and parse(lines[-1]) == record["last_record"],
                "Original diagnostic last marker differs")
        disposition = "REJECTED_DIAGNOSTIC_ZERO_ADMISSION"
    return {"recorded_original_disposition": disposition,
            "recorded_original_leaf_stages": 1, "decoded_objects": 0,
            "decoded_object_bytes": 0, "exact_object_parts": 0,
            "original_run_id": binding["original_run_id"], "full_conjecture": "UNRESOLVED"}


def _verify(root, name, value, binding):
    """Internal validator; fixtures provide isolated synthetic bindings.

    The production entry points below always obtain the binding from BINDINGS.
    """
    root = Path(root).resolve(strict=True)
    require(root.is_dir(), "Missing repository root")
    prefix = name.rsplit("/", 1)[0] + "/"
    safe_path(name)
    reads = {}
    def read(path, pin, maximum=MAX_EXPORT_BYTES):
        raw = read_exact(root, path, pin, maximum)
        reads[path] = digest(raw)
        return raw
    manifest_raw = read(name, binding["manifest"], MAX_METADATA_BYTES)
    require(parse(manifest_raw) == value, "Parsed and exact manifest values differ")
    files = validate_manifest(value, binding)
    receipt_raw = read(prefix + "LEAN_VERIFICATION.redacted.json",
                       binding["receipt"], MAX_METADATA_BYTES)
    require(digest(receipt_raw) == pin_fields(files[0]),
            "Flat public receipt does not match logical member")
    receipt = parse(receipt_raw)
    custody = {basename: parse(read(prefix + basename, pin, MAX_METADATA_BYTES))
               for basename, pin in binding["custody"].items()}
    require(all(safe_path(basename).name == basename for basename in binding["custody"]),
            "Fixed custody record is not a flat basename")
    item, stages = validate_receipt(receipt, binding, value)
    if binding["kind"] == "admitted":
        detail = verify_admitted(
            root, prefix, value, binding, receipt, item, stages, custody, read)
    else:
        detail = verify_rejected(
            root, prefix, value, binding, receipt, item, stages, custody, read)
    detail.update({
        "public_exported_members": len(files),
        "exact_custody_members_rehashed": len(reads),
        "raw_manifest": digest(manifest_raw),
        "canonical_wire_manifest_sha256": wire_identity(value),
        "admitted_modules": list(value["admitted_modules"]),
        "original_receipt_pin_preserved": value["original_receipt"],
        "original_unredacted_receipt_bytes_reacquired": False,
        "proofs_rerun_by_this_inspector": False,
        "compiler_acceptance_claimed": False,
        "scope": "Exact retained public-export custody, not fresh admission",
        "note": "Setup/provider paths embedded in the pinned historical receipt are "
                "archive/runtime provenance, not new checkout-file obligations. "
                "Only the declared export members and explicit custody evidence "
                "are read; every mapped member is checked from actual bytes."})
    return detail


def verify(root, name, value):
    require(name in BINDINGS, "Unreviewed PUBLIC_EXPORT manifest path")
    return _verify(root, name, value, BINDINGS[name])


def inspect(name, value, rows, *, root):
    """Return None only for other manifest families; recognized failures are fatal."""
    recognized = name in BINDINGS
    unknown_same_family = (
        isinstance(name, str) and name.rsplit("/", 1)[-1] == "PUBLIC_EXPORT_MANIFEST.json"
        and isinstance(value, dict) and value.get("schema") == SCHEMA)
    if not recognized and not unknown_same_family:
        return None
    result = {"path": name, "schema": SCHEMA, "status": "needs-schema-review",
              "compiler_acceptance_claimed": False}
    try:
        result.update(verify(root, name, value))
        result["status"] = "inspected-archive-metadata"
    except (ValueError, KeyError, TypeError, OSError, UnicodeError,
            binascii.Error, OverflowError, RecursionError) as error:
        result["error"] = str(error)
    return result
