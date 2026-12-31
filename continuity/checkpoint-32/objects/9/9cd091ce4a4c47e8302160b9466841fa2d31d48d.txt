#!/usr/bin/env python3
"""Append one reviewed additions table to genuine successful ledger DATA.

This program is checkout-read-only. It does not fetch, create Git objects,
publish refs, execute archive members, run Lean, or grant acceptance.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import os
import signal
import stat
import sys
import types

BASELINE = "517b895d18591aaa1fb7730d1e016de89cc23153"
BASELINE_TREE = "b193c5ab4e7b8ac1a74d177cb43a082746c9b80c"
MANIFEST = "docs/history/physical_migration.json"
PRESERVATION = "docs/audit/preservation_changes.json"
PRESERVED_KEY = "accepted_post14d_integration"
FILE_CAP = 201326592
TOTAL_CAP = 805306368
TREE_CAP = 33554432
ROW_CAP = 131072
LIMITS = {"address_space_bytes":4294967296, "cpu_seconds":600,
          "wall_seconds":900, "file_bytes":201326592,
          "total_output_bytes":805306368, "output_files":9,
          "git_seconds":45, "git_tree_bytes":33554432}
LIBRARIES = {
    "integrate_post14d.py": {"bytes":39434, "sha256":"7b4cb9238f281c644059b891e69ab4d8409a0a71631d6868f989d61ee5f21590", "git_blob":"361213ef7e94d79133d5d69d871386477c1135b8"},
    "repair_physical_ledger.py": {"bytes":41370, "sha256":"f028dd1f555cd2f43bc8ecc9f333cdaf7491823b61e000125f3761edb50fe4bc", "git_blob":"0418c21fcee6b6d5909ae4c807c8e2c9819ea919"},
    "physical_migration.py": {"bytes":18001, "sha256":"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece", "git_blob":"a4087535605e2566318d0efec5c68f14705d8e4e"}
}
SPEC_PIN = {"bytes":9245, "sha256":"23a1a059a04f1194b470ac78becd3ed3242fdd03f9eff5422d641554304008de", "git_blob":"aaeae6a24c8d48a358fdf425ced23ec28569f884"}
RECEIPT_PIN = {"bytes":419209, "sha256":"bef322ddddc675c5d1d2f85be7c2830277e00b8b510d9512f9454cddba2b033f", "git_blob":"56a962810b4db7ed6c6a64365341741a304d6e25"}
AUDIT_PIN = {"bytes":9608, "sha256":"88504977eb4cfeb17a287501deccd853f98039317a4d1dea9bd6397ed3eddb51", "git_blob":"6e7109fdd5f3b81ced79e5abbd0b4921bdb479d5"}
POST14D_FILES = {"fixed14d.manifest.json", "integrated.manifest.json",
    "integration.patches.json", "source-pairs.jsonl", "operation-accounting.json",
    "candidate-plan.json", "integration-report.json", "terminal.json"}
APPEND_FILES = {"input.manifest.json", "appended.manifest.json", "append.patches.json",
    "row-accounting.json", "tree-proof.json", "candidate-plan.json",
    "append-report.json", "terminal.json"}
METADATA_FILES = {"input.manifest.json", "composed.manifest.json", "metadata.patches.json",
    "owner-accounting.json", "source-pairs.jsonl", "candidate-plan.json",
    "metadata-report.json", "terminal.json"}
METADATA_RECEIPTS = {"metadata-phase.json", "metadata-stdout.txt", "metadata-stderr.txt",
    "append-phase.json", "append-stdout.txt", "append-stderr.txt",
    "append-terminal.json", "append-report.json", "append-candidate-plan.json",
    "registration-binding.json"}
METADATA_LIBRARIES = {
    "compose_metadata_owners.py": {
        "bytes": 50953,
        "sha256": "b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4",
        "git_blob": "a8321bd112a7336c59ccef10ee405f2daf864141"
    },
    "register_exact_metadata.py": {
        "bytes": 16076,
        "sha256": "3a9524bede7dad027d96bafdb22bcf5d423d7238ff5590a96e2d3183eb5933c3",
        "git_blob": "81d7018d7811329fd62575ad1340130c914a3e8a"
    },
    "inspect_metadata_owner.py": {
        "bytes": 20507,
        "sha256": "8dad3e701f32d0e661baf120aba7ab97093938f6c01d97441767cecd75b9af78",
        "git_blob": "3bfed4a4433744b0d3c1932b5896feab02e07e3d"
    }
}
METADATA_COMPONENT = {
    "program": {
        "bytes": 50953,
        "sha256": "b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4",
        "git_blob": "a8321bd112a7336c59ccef10ee405f2daf864141"
    },
    "tests": {
        "bytes": 27356,
        "sha256": "79d0c6ac2361691444a17f671b1091c25e930076bfe364d65c09c75b59793ee8",
        "git_blob": "33418364c01e29d45d0d341cfed7df280cd88fb0"
    },
    "required_python_cases": 31,
    "source": {
        "bytes": 14920,
        "sha256": "10f30884993a0749362d340d068f2848b1ab6b70c3df26e43a94aa48ea6443dd",
        "git_blob": "0e343b4d9244d08e72e60926d60703e6f84d00ae"
    },
    "derivation": {
        "bytes": 367540,
        "sha256": "ea5e49892574b81118e248533cdb59bc83d8222996694b68fc3702c33ad02b24",
        "git_blob": "336af64fcd20975e3523ec8766958e90c4b43482"
    },
    "Root_source_adoption": {
        "bytes": 12026,
        "sha256": "14b1bdd324843f1222d83fea30d04b1bfde993c8506f3133d37bb127255258fd",
        "git_blob": "ba1c1fe548d02f55fb5adb310b3c7f243e1d41c0"
    },
    "adoption_file": "metadata-input/Root-source-adoption.json",
    "selection": {
        "bytes": 1191351,
        "sha256": "88239804926c5ae3dae790dfbddca578fca54095b946b39d0e26196f76479a0e",
        "git_blob": "a376794c138376aed05964c0175782254aef689c"
    },
    "selection_file": "metadata-input/selection.json",
    "original_DATA": {
        "bytes": 8329,
        "sha256": "aae18198702014563c4ccae686384f5229dc45118b54cbecf61a3ce9de5be352",
        "git_blob": "5842688cdf279514f3e40929baadfb396b16adce"
    },
    "original_DATA_file": "metadata-input/original-DATA.json",
    "predicate_libraries": {
        "compose_metadata_owners.py": {
            "bytes": 50953,
            "sha256": "b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4",
            "git_blob": "a8321bd112a7336c59ccef10ee405f2daf864141"
        },
        "register_exact_metadata.py": {
            "bytes": 16076,
            "sha256": "3a9524bede7dad027d96bafdb22bcf5d423d7238ff5590a96e2d3183eb5933c3",
            "git_blob": "81d7018d7811329fd62575ad1340130c914a3e8a"
        },
        "inspect_metadata_owner.py": {
            "bytes": 20507,
            "sha256": "8dad3e701f32d0e661baf120aba7ab97093938f6c01d97441767cecd75b9af78",
            "git_blob": "3bfed4a4433744b0d3c1932b5896feab02e07e3d"
        }
    }
}

METADATA_PRODUCER = {
    "schema": "p196.metadata-producer.current95-selection.v1",
    "program": {
        "bytes": 50953,
        "sha256": "b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4",
        "git_blob": "a8321bd112a7336c59ccef10ee405f2daf864141"
    },
    "tests": {
        "bytes": 27356,
        "sha256": "79d0c6ac2361691444a17f671b1091c25e930076bfe364d65c09c75b59793ee8",
        "git_blob": "33418364c01e29d45d0d341cfed7df280cd88fb0"
    },
    "required_python_cases": 31,
    "required_case_counts": {
        "append": 22,
        "wrapper": 30,
        "metadata": 31,
        "guard": 12,
        "total": 95
    },
    "source": {
        "bytes": 1410324,
        "sha256": "738dc064758982a1c734dfdc1037b1adefb2b48e900fae9899b92bbcadb55c6f",
        "git_blob": "42f1d83c00793d3a44f92c7f55a99131901bf822"
    },
    "source_file": "metadata-input/current95-SOURCE.json",
    "Root_source_adoption": {
        "bytes": 5333,
        "sha256": "b4634156e8520ce5489b5e9399f781112d24d73b4de39fe9ae8dafc361efe68c",
        "git_blob": "daeed082b3230e198be780ba2d5e20ad239bad57"
    },
    "adoption_file": "metadata-input/Root-current95-SOURCE.json",
    "current_operative": {
        "integration_controller.py": {
            "bytes": 111050,
            "sha256": "528377a3280978d8b0d021b30b5ad7e4cf750d630c395b1452c2b5274ae949fb",
            "git_blob": "0ca24b9e439d4edfe0b081d2c0b826df5826094b"
        },
        "runtime-spec.json": {
            "bytes": 29132,
            "sha256": "62d1dcacfe2f82c23a1e74f84a6db0f251ed8dc9d15b62516a34758c647ed423",
            "git_blob": "07e342a2296f33207650d3457e3fa03605078d6b"
        },
        "test_integration_controller.py": {
            "bytes": 72642,
            "sha256": "82a7bca31a12d9ca165164abd54ed2ca503b4ac28d0867d49c9bb854d7509769",
            "git_blob": "60b0ab83eb5da3c79f72c2765bebc0beefd0367f"
        }
    },
    "selection": {
        "bytes": 1191351,
        "sha256": "88239804926c5ae3dae790dfbddca578fca54095b946b39d0e26196f76479a0e",
        "git_blob": "a376794c138376aed05964c0175782254aef689c"
    },
    "selection_file": "metadata-input/selection.json",
    "original_DATA": {
        "bytes": 8329,
        "sha256": "aae18198702014563c4ccae686384f5229dc45118b54cbecf61a3ce9de5be352",
        "git_blob": "5842688cdf279514f3e40929baadfb396b16adce"
    },
    "original_DATA_file": "metadata-input/original-DATA.json",
    "predicate_libraries": {
        "compose_metadata_owners.py": {
            "bytes": 50953,
            "sha256": "b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4",
            "git_blob": "a8321bd112a7336c59ccef10ee405f2daf864141"
        },
        "register_exact_metadata.py": {
            "bytes": 16076,
            "sha256": "3a9524bede7dad027d96bafdb22bcf5d423d7238ff5590a96e2d3183eb5933c3",
            "git_blob": "81d7018d7811329fd62575ad1340130c914a3e8a"
        },
        "inspect_metadata_owner.py": {
            "bytes": 20507,
            "sha256": "8dad3e701f32d0e661baf120aba7ab97093938f6c01d97441767cecd75b9af78",
            "git_blob": "3bfed4a4433744b0d3c1932b5896feab02e07e3d"
        }
    },
    "component_history": {
        "program": {
            "bytes": 50953,
            "sha256": "b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4",
            "git_blob": "a8321bd112a7336c59ccef10ee405f2daf864141"
        },
        "tests": {
            "bytes": 27356,
            "sha256": "79d0c6ac2361691444a17f671b1091c25e930076bfe364d65c09c75b59793ee8",
            "git_blob": "33418364c01e29d45d0d341cfed7df280cd88fb0"
        },
        "required_python_cases": 31,
        "source": {
            "bytes": 14920,
            "sha256": "10f30884993a0749362d340d068f2848b1ab6b70c3df26e43a94aa48ea6443dd",
            "git_blob": "0e343b4d9244d08e72e60926d60703e6f84d00ae"
        },
        "derivation": {
            "bytes": 367540,
            "sha256": "ea5e49892574b81118e248533cdb59bc83d8222996694b68fc3702c33ad02b24",
            "git_blob": "336af64fcd20975e3523ec8766958e90c4b43482"
        },
        "Root_source_adoption": {
            "bytes": 12026,
            "sha256": "14b1bdd324843f1222d83fea30d04b1bfde993c8506f3133d37bb127255258fd",
            "git_blob": "ba1c1fe548d02f55fb5adb310b3c7f243e1d41c0"
        },
        "adoption_file": "metadata-input/Root-source-adoption.json",
        "selection": {
            "bytes": 1191351,
            "sha256": "88239804926c5ae3dae790dfbddca578fca54095b946b39d0e26196f76479a0e",
            "git_blob": "a376794c138376aed05964c0175782254aef689c"
        },
        "selection_file": "metadata-input/selection.json",
        "original_DATA": {
            "bytes": 8329,
            "sha256": "aae18198702014563c4ccae686384f5229dc45118b54cbecf61a3ce9de5be352",
            "git_blob": "5842688cdf279514f3e40929baadfb396b16adce"
        },
        "original_DATA_file": "metadata-input/original-DATA.json",
        "predicate_libraries": {
            "compose_metadata_owners.py": {
                "bytes": 50953,
                "sha256": "b24c32febc7c6a0e9287e2f858c160db2ed940d9bc1af747dc728b8f7205abd4",
                "git_blob": "a8321bd112a7336c59ccef10ee405f2daf864141"
            },
            "register_exact_metadata.py": {
                "bytes": 16076,
                "sha256": "3a9524bede7dad027d96bafdb22bcf5d423d7238ff5590a96e2d3183eb5933c3",
                "git_blob": "81d7018d7811329fd62575ad1340130c914a3e8a"
            },
            "inspect_metadata_owner.py": {
                "bytes": 20507,
                "sha256": "8dad3e701f32d0e661baf120aba7ab97093938f6c01d97441767cecd75b9af78",
                "git_blob": "3bfed4a4433744b0d3c1932b5896feab02e07e3d"
            }
        }
    },
    "current_DATA": {
        "bytes": 44714,
        "sha256": "03570de66b981561cdb1a6df1bd0cf7a28f5f5850a3ec14a9bf59ace236a6abc",
        "git_blob": "f0ba7889a37ec6b4ccc9089da20985ad355e73fc"
    },
    "current_DATA_file": "metadata-input/Root-current95-DATA.json"
}

METADATA_OBSERVATIONS = {"execution.json","Root-controls.json","candidate.json","candidate-commit.raw"}
for _suite in ("append","wrapper","metadata"):
    METADATA_OBSERVATIONS.update({_suite+"-cases.json",_suite+"-phase.json",
                                  _suite+"-stdout.txt",_suite+"-stderr.txt"})
METADATA_TRANSPORT_LIMITS = {"compressed_part_bytes":8388608,"selected_files":34,
    "catalog_files":2048,"catalog_parts":4095,"catalog_bytes":16777216,
    "catalog_uncompressed_total":3221225472,"catalog_compressed_total":2147483648,
    "catalog_file_bytes":536870912,"selected_file_bytes":201326592,
    "selected_total_bytes":805306368,"selected_compressed_total":805306368,
    "tree_bytes":33554432,"git_seconds":45,"address_space_bytes":4294967296,
    "cpu_seconds":600,"wall_seconds":900,"receipt_bytes":16777216}

ALLOWED = APPEND_FILES | {"failure.json"}
STATE = {"stage":"start", "outputs":{}, "genuine_input_authenticated":False,
         "repository_mutated":False, "git_objects_created":False,
         "refs_changed":False, "native_commands":0}

class Refusal(ValueError):
    pass

def need(value, label):
    if not value:
        raise Refusal(label)

def identity(data):
    return {"bytes":len(data), "sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}

def digest(value, length):
    return isinstance(value, str) and len(value) == length and all(c in "0123456789abcdef" for c in value)

def pin(value):
    need(isinstance(value, dict) and set(value) == {"bytes","sha256","git_blob"}, "COMPLETE_PIN")
    need(type(value["bytes"]) is int and 0 <= value["bytes"] <= FILE_CAP
         and digest(value["sha256"],64) and digest(value["git_blob"],40), "PIN_VALUES")
    return value

def read_file(path, cap=FILE_CAP):
    path = Path(path)
    need(not path.is_symlink(), "SYMLINK_INPUT")
    fd = os.open(path, os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
             and 0 <= before.st_size <= cap, "REGULAR_INPUT_BOUND")
        blocks, size = [], 0
        while True:
            block = os.read(fd, min(1048576, cap + 1 - size))
            if not block:
                break
            blocks.append(block)
            size += len(block)
            need(size <= cap, "READ_BOUND")
        after = os.fstat(fd)
        need(size == before.st_size and
             (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns) ==
             (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns), "INPUT_CHANGED")
        return b"".join(blocks)
    finally:
        os.close(fd)

def authenticate(raw, expected, label):
    need(identity(raw) == pin(expected), "IDENTITY:" + label)
    return expected

def load_libraries(root):
    modules = []
    for index, (name, expected) in enumerate(LIBRARIES.items()):
        raw = read_file(root / name, expected["bytes"] + 1)
        authenticate(raw, expected, name)
        mod = types.ModuleType("_p196_append_literal_" + str(index))
        mod.__file__ = str(root / name)
        sys.modules[mod.__name__] = mod
        exec(compile(raw, mod.__file__, "exec"), mod.__dict__)
        modules.append(mod)
    return tuple(modules)

def safe_path(name):
    need(isinstance(name,str) and name and "\0" not in name and "\\" not in name, "PATH_TYPE")
    p = PurePosixPath(name)
    need(not p.is_absolute() and str(p) == name and
         all(x not in {"",".",".."} and x.lower() != ".git" for x in name.split("/")),
         "PATH_ESCAPE")
    return name

def source_tuple(value):
    need(isinstance(value,dict) and digest(value.get("commit"),40)
         and digest(value.get("tree"),40), "SOURCE_TUPLE")
    return {"commit":value["commit"], "tree":value["tree"]}

def selected_table(I, profile, raw):
    need(profile.get("schema") == "p196.ledger-append.profile.v1", "PROFILE_SCHEMA")
    need(profile["limits"] == LIMITS and profile["maximum_tree_rows"] == ROW_CAP, "FIXED_BOUNDS")
    need(profile["baseline"] == {"commit":BASELINE,"tree":BASELINE_TREE}, "FIXED_BASELINE")
    need(all(profile.get(k) is None for k in ("current_successful_input","Root_DATA_admission",
         "execution_authority","native_acceptance","canonical_gate_result")), "INERT_SOURCE_PROFILE")
    authenticate(raw, profile["table"], "selected additions table")
    table = I.parsed(raw)
    need(table["schema"] == profile["table_schema"] and
         table["schema"] in {"p196.accepted-post09c8-new-files.v1",
                            "p196.declared-post09c8-new-files.v1"}, "TABLE_SCHEMA")
    for key in ("source_base","source_target","stages","counts"):
        need(table[key] == profile[key], "PROFILE_TABLE:" + key)
    source_tuple(table["source_base"]); source_tuple(table["source_target"])
    need(profile["input_kind"] in {"post14d","ledger-append","metadata-owner-composition"}, "INPUT_KIND")
    need(profile["continuation_key"] == "accepted_intake_append_" + profile["table"]["git_blob"],
         "TABLE_BOUND_KEY")
    if profile["input_kind"] == "post14d":
        need(profile["predecessor_table"] is None and
             table["source_base"] == {"commit":I.TARGET,"tree":I.TARGET_TREE}, "FIRST_STAGE_BASE")
    else:
        pin(profile["predecessor_table"])
    stages, rows, counts = table["stages"], table["new_files"], table["counts"]
    need(isinstance(stages,list) and 1 <= len(stages) <= 16 and
         isinstance(rows,list) and 1 <= len(rows) <= ROW_CAP, "TABLE_DOMAIN")
    need(len({s["name"] for s in stages}) == len(stages), "DUPLICATE_STAGE")
    allowed = profile["allowed_roots"]
    need(isinstance(allowed,list) and allowed and len(set(allowed)) == len(allowed)
         and all(x in {"docs","research","calculation","reports","results"} for x in allowed),
         "REVIEWED_ARCHIVAL_ROOTS")
    seen, offset, previous = set(), 0, table["source_base"]
    row_keys = {"path","blob","mode","bytes","reason","post09c8_stage",
                "sha256","original_path","original_commit"}
    for stage in stages:
        need(isinstance(stage["name"],str) and stage["name"] and
             type(stage["added"]) is int and stage["added"] > 0 and
             {"commit":stage["before_commit"],"tree":stage["before_tree"]} == previous, "STAGE_CHAIN")
        previous = source_tuple({"commit":stage["after_commit"],"tree":stage["after_tree"]})
        group = rows[offset:offset+stage["added"]]
        need(len(group) == stage["added"], "STAGE_ROW_COUNT")
        for row in group:
            need(isinstance(row,dict) and set(row) <= row_keys and
                 {"path","blob","mode","bytes","reason","post09c8_stage"} <= set(row), "ADDITION_ROW_SHAPE")
            path = safe_path(row["path"])
            need(path.split("/")[0] in allowed and path not in seen, "NEW_PATH_DOMAIN")
            seen.add(path)
            need(row["post09c8_stage"] == stage["name"] and digest(row["blob"],40)
                 and row["mode"] in {"100644","100755"} and type(row["bytes"]) is int
                 and 0 <= row["bytes"] <= FILE_CAP and isinstance(row["reason"],str)
                 and row["reason"].strip(), "ADDITION_ROW_VALUES")
            need("sha256" not in row or digest(row["sha256"],64), "OPTIONAL_SHA256")
            need(("original_path" in row) == ("original_commit" in row), "ORIGIN_PAIR")
            if "original_path" in row:
                safe_path(row["original_path"])
                need(digest(row["original_commit"],40), "ORIGINAL_COMMIT")
        offset += stage["added"]
    need(offset == len(rows) and previous == table["source_target"], "FINAL_STAGE_DOMAIN")
    need(all(type(counts[k]) is int for k in ("added","modified","deleted","base_files","target_files")),
         "INTEGER_COUNTS")
    need(counts["added"] == len(rows) and counts["modified"] == 0 and counts["deleted"] == 0
         and type(counts["base_files"]) is int and counts["base_files"] > 0
         and counts["target_files"] == counts["base_files"] + len(rows) <= ROW_CAP, "TABLE_COUNTS")
    for label in ("retained_predecessor_aliases","within_attachment_aliases","inline_originals","opaque_content_aliases"):
        need(label not in table or isinstance(table[label],list), "ALIAS_DOMAIN")
    if "ref_updates" in table:
        need(type(table["ref_updates"]) is list and len(table["ref_updates"]) == 0,
             "INERT_REF_UPDATES_ONLY")
    arrays = {"stages","new_files","retained_predecessor_aliases","within_attachment_aliases",
              "inline_originals","opaque_content_aliases","ref_updates"}
    need(all(not isinstance(value,list) or key in arrays for key,value in table.items()),
         "UNRECOGNIZED_TABLE_ARRAY")
    return table

def size_tree(I, E, repo, selected):
    selected = source_tuple(selected)
    got = E.git_read(repo, ["rev-parse","--verify",selected["commit"]+"^{tree}"],128).strip().decode("ascii")
    need(got == selected["tree"], "FIXED_TREE")
    raw = E.git_read(repo, ["ls-tree","-r","-l","-z",selected["commit"]],TREE_CAP)
    leaves = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        header, path_raw = record.split(b"\t",1)
        mode, kind, blob, length = header.decode("ascii").split()
        path = safe_path(path_raw.decode("utf-8",errors="strict"))
        need(kind == "blob" and mode in {"100644","100755"} and digest(blob,40)
             and length.isdecimal() and path not in leaves, "TREE_LEAF")
        leaves[path] = {"mode":mode,"git_blob":blob,"bytes":int(length)}
        need(len(leaves) <= ROW_CAP, "TREE_ROW_BOUND")
    need(I.hierarchy_hash(leaves) == selected["tree"], "WHOLE_REHASHED_TREE")
    return leaves

def logical_tree(leaves):
    return {p:{"mode":r["mode"],"git_blob":r["git_blob"]} for p,r in leaves.items()}

def exact_additions(before, after, rows):
    expected = {r["path"]:{"mode":r["mode"],"git_blob":r["blob"],"bytes":r["bytes"]} for r in rows}
    need(len(expected) == len(rows) and not (set(before) & set(expected)), "ADDITION_COLLISION")
    need(set(after) - set(before) == set(expected) and not (set(before)-set(after)), "COMPLETE_ADDITION_DOMAIN")
    need(all(after[p] == row for p,row in before.items()), "EXISTING_LEAF_CHANGED")
    need(all(after[p] == row for p,row in expected.items()), "ADDITION_IDENTITY")
    return {"added":len(rows),"modified":0,"deleted":0,
            "base_files":len(before),"target_files":len(after)}

def alias_identity(row):
    value = row["identity"]
    mode = row.get("mode",value.get("mode"))
    need(mode in {"100644","100755"} and digest(value.get("git_blob"),40)
         and type(value.get("bytes")) is int and 0 <= value["bytes"] <= FILE_CAP, "ALIAS_IDENTITY")
    need(value.get("mode",mode) == mode and value.get("type","blob") == "blob" and
         (value.get("sha256") is None or digest(value["sha256"],64)), "ALIAS_TYPE")
    return mode, value

def verify_aliases(table, base, target, read_blob, stage_name):
    seen, checked = set(), []
    for kind in ("retained_predecessor_aliases","within_attachment_aliases","opaque_content_aliases"):
        for row in table.get(kind,[]):
            if row.get("stage", table["stages"][-1]["name"]) != stage_name:
                continue
            original, dest = safe_path(row["original_path"]), safe_path(row["canonical_path"])
            selector = (kind,row.get("stage"),original)
            need(selector not in seen, "DUPLICATE_ALIAS"); seen.add(selector)
            mode, value = alias_identity(row)
            expected = {"mode":mode,"git_blob":value["git_blob"],"bytes":value["bytes"]}
            need(target.get(dest) == expected, "ALIAS_TARGET")
            if kind in {"retained_predecessor_aliases","opaque_content_aliases"}:
                need(base.get(dest) == expected, "RETAINED_ALIAS_NOT_BASE")
            else:
                need(dest in {r["path"] for r in table["new_files"]}, "INTERNAL_ALIAS_NOT_ADDITION")
            if value.get("sha256") is not None:
                need(identity(read_blob(value["git_blob"],value["bytes"])) ==
                     {k:value[k] for k in ("bytes","sha256","git_blob")}, "ALIAS_WHOLE_SHA")
            record = {"kind":kind,"original_path":original,"canonical_path":dest,
                      "mode":mode,"identity":value}
            if kind == "opaque_content_aliases":
                record["logical_subject_path"] = safe_path(row["logical_subject_path"])
                need(digest(row["source_snapshot"],40) and isinstance(row["qualification"],str)
                     and row["qualification"].strip(), "OPAQUE_ALIAS_PROVENANCE")
                record["source_snapshot"] = row["source_snapshot"]
                record["qualification"] = row["qualification"]
            checked.append(record)
    for row in table.get("inline_originals",[]):
        if row.get("stage", table["stages"][-1]["name"]) != stage_name:
            continue
        original = safe_path(row["original_path"])
        need(("inline",original) not in seen, "DUPLICATE_INLINE"); seen.add(("inline",original))
        mode, value = alias_identity(row)
        need(isinstance(row["complete_utf8"],str), "INLINE_BODY")
        body = row["complete_utf8"].encode("utf-8")
        need(identity(body) == {k:value[k] for k in ("bytes","sha256","git_blob")}, "INLINE_WHOLE_IDENTITY")
        checked.append({"kind":"inline_original","original_path":original,"mode":mode,
                        "identity":value,"complete_utf8":row["complete_utf8"]})
    return checked

def verify_stages(I, E, repo, profile, table, base, read_blob):
    current, offset, proofs, aliases = base, 0, [], []
    need(len(base) == table["counts"]["base_files"], "ACTUAL_BASE_COUNT")
    for stage in table["stages"]:
        after = size_tree(I,E,repo,{"commit":stage["after_commit"],"tree":stage["after_tree"]})
        rows = table["new_files"][offset:offset+stage["added"]]
        delta = exact_additions(current,after,rows)
        for row in rows:
            if "sha256" in row:
                need(identity(read_blob(row["blob"],row["bytes"])) ==
                     {"bytes":row["bytes"],"sha256":row["sha256"],"git_blob":row["blob"]},
                     "KNOWN_ADDITION_WHOLE_SHA")
        aliases.extend(verify_aliases(table,current,after,read_blob,stage["name"]))
        proofs.append({"stage":stage,"delta":delta,"complete_tree_rehashed":True,
                       "unchanged_before_leaf_tuples":len(current)})
        current, offset = after, offset+stage["added"]
    need(len(current) == table["counts"]["target_files"], "ACTUAL_TARGET_COUNT")
    need(len(aliases) == sum(len(table.get(k,[])) for k in
         ("retained_predecessor_aliases","within_attachment_aliases","inline_originals","opaque_content_aliases")),
         "COMPLETE_ALIAS_STAGE_DOMAIN")
    return current, proofs, aliases


def physical_adoptions(I, root, profile):
    proofs = profile["stage_proofs"]
    need(len(proofs) == len(profile["stages"]), "PHYSICAL_ADOPTION_DOMAIN")
    out = []
    for stage, proof in zip(profile["stages"],proofs):
        need(proof["stage"] == stage["name"], "PHYSICAL_ADOPTION_ORDER")
        raw = read_file(root / safe_path(proof["adoption_file"]),4*1024*1024)
        authenticate(raw,proof["adoption"],"genuine physical adoption")
        doc = I.parsed(raw)
        need(source_tuple(doc["candidate"]) == {"commit":stage["after_commit"],"tree":stage["after_tree"]}
             and doc["source"] == proof["source"] and doc["actual"] == proof["actual"],
             "PHYSICAL_ADOPTION_EXACT_JOIN")
        out.append({"stage":stage["name"],"source":pin(proof["source"]),
                    "actual":pin(proof["actual"]),"Root_adoption":pin(proof["adoption"])})
    return out

def input_producer_adoption(I, root, profile):
    if profile["input_kind"] == "metadata-owner-composition":
        return metadata_producer_adoption(I,root,profile)
    if profile["input_kind"] != "post14d":
        need(profile.get("input_producer") is None, "APPEND_PRODUCER_IS_CURRENT_SELF")
        return None
    selected = profile["input_producer"]
    need(selected["predicate_library"] == LIBRARIES["integrate_post14d.py"],
         "LITERAL_INPUT_PREDICATE_LIBRARY")
    raw = read_file(root / safe_path(selected["adoption_file"]),1048576)
    authenticate(raw,selected["Root_source_adoption"],"genuine exact-five producer source adoption")
    doc = I.parsed(raw)
    need(doc["schema"] == "p196.post14d-exact-five-preexisting-owners-source-adoption.v1"
         and doc["status"] == "ACCEPTED_EXACT_FIVE_PREEXISTING_OWNERS_SOURCE"
         and doc["source"] == selected["source"]
         and doc["independent_review"] == selected["independent_review"]
         and doc["current_operative"]["helper"] == pin(selected["program"])["git_blob"]
         and doc["current_operative"]["tests"] == pin(selected["tests"])["git_blob"]
         and type(selected["required_python_cases"]) is int
         and selected["required_python_cases"] == 18
         and doc["current_operative"]["required_python_cases"] == selected["required_python_cases"]
         and all(doc[k] is None for k in ("actual_python","actual_integration",
             "actual_canonical_gates","actual_native","actual_activation")),
         "EXACT_FIVE_PRODUCER_SOURCE_JOIN")
    return {"program":selected["program"],"tests":selected["tests"],
            "required_python_cases":selected["required_python_cases"],
            "source":selected["source"],"independent_review":selected["independent_review"],
            "Root_source_adoption":selected["Root_source_adoption"],
            "predicate_library":selected["predicate_library"],
            "qualification":"Exact adopted production source only; complete successful input and its separate genuine Root DATA admission remain required."}

def verify_input_plan(I, plan, selected, after_pin):
    need(plan["base_commit"] == selected["commit"] and plan["base_tree"] == selected["tree"]
         and plan["ordered_parents"] == [selected["commit"]]
         and plan["actual_commit"] is None and plan["actual_tree_created"] is False,
         "INPUT_PLAN_SOURCE_SCOPE")
    directories = plan["directories"]
    expected_domain = [("docs/history","physical_migration.json"),("docs","history"),("","docs")]
    need(len(directories) == 3, "INPUT_PLAN_DIRECTORY_DOMAIN")
    previous_before, child = None, after_pin["git_blob"]
    for row, (directory,name) in zip(directories,expected_domain):
        need(row["directory"] == directory and row["changed_name"] == name
             and I.tree_hash(row["before"]) == row["before_tree"]
             and I.tree_hash(row["after"]) == row["after_tree"], "INPUT_PLAN_TYPED_TREE")
        selected_rows = [r for r in row["before"] if r["path"] == name]
        need(len(selected_rows) == 1, "INPUT_PLAN_CHILD")
        selected_row = selected_rows[0]
        if previous_before is None:
            need(selected_row["mode"] == "100644" and selected_row["type"] == "blob"
                 and selected_row["sha"] == plan["operation"]["before"]["git_blob"], "INPUT_PLAN_OLD_MAP")
        else:
            need(selected_row["mode"] == "040000" and selected_row["type"] == "tree"
                 and selected_row["sha"] == previous_before, "INPUT_PLAN_BEFORE_CHAIN")
        need(row["after"] == [dict(r,sha=child) if r["path"] == name else dict(r) for r in row["before"]],
             "INPUT_PLAN_LITERAL_BOUNDARIES")
        previous_before, child = row["before_tree"], row["after_tree"]
    need(previous_before == selected["tree"] and child == plan["tree"], "INPUT_PLAN_ROOTS")
    return child

def input_custody(I, E, L, folder, profile, profile_pin, binding_raw, adoption_raw, self_pin, source_root=None):
    if profile["input_kind"] == "metadata-owner-composition":
        return metadata_input_custody(I,E,L,folder,source_root,profile,profile_pin,binding_raw,adoption_raw)
    binding = I.parsed(binding_raw)
    need(binding.get("schema") == "p196.ledger-append.input-binding.v1"
         and binding.get("status") == "ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT",
         "MISSING_GENUINE_SUCCESSFUL_INPUT")
    need(binding["profile"] == profile_pin and binding["input_kind"] == profile["input_kind"]
         and binding["source_base"] == profile["source_base"]
         and binding["source_target"] == profile["source_target"]
         and binding["execution_authority"] is None, "INPUT_BINDING_SCOPE")
    files = binding["source_input_files"]
    expected = POST14D_FILES if profile["input_kind"] == "post14d" else APPEND_FILES
    need(isinstance(files,dict) and set(files) == expected, "COMPLETE_INPUT_OUTPUT_DOMAIN")
    for value in files.values():
        pin(value)
    authenticate(adoption_raw,binding["Root_DATA_adoption"],"genuine successful input DATA adoption")
    adoption = I.parsed(adoption_raw)
    need(adoption.get("schema") == "p196.Root-ledger-input-DATA.v1"
         and adoption.get("status") == "ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT"
         and adoption.get("author") == "/root", "ROOT_DATA_RECORD_SCOPE")
    need(adoption["input_kind"] == profile["input_kind"]
         and adoption["source_target"] == profile["source_base"]
         and adoption["source_input_files"] == files
         and type(adoption["actual_source_process_exit"]) is int
         and adoption["actual_source_process_exit"] == 0
         and adoption["actual_source_process_complete"] is True
         and adoption["native_acceptance"] is None, "ROOT_DATA_COMPLETE_INPUT_JOIN")
    need(folder.is_dir() and not folder.is_symlink()
         and not (folder/"failure.json").exists(), "SUCCESSFUL_INPUT_FOLDER")
    selected = {}
    map_name = "integrated.manifest.json" if profile["input_kind"] == "post14d" else "appended.manifest.json"
    before_name = "fixed14d.manifest.json" if profile["input_kind"] == "post14d" else "input.manifest.json"
    patch_name = "integration.patches.json" if profile["input_kind"] == "post14d" else "append.patches.json"
    report_name = "integration-report.json" if profile["input_kind"] == "post14d" else "append-report.json"
    for name in sorted(expected):
        raw = read_file(folder/name)
        authenticate(raw,files[name],"whole original output/"+name)
        if name in {map_name,before_name,patch_name,report_name,"terminal.json","candidate-plan.json"}:
            selected[name] = raw
    before, after = selected[before_name], selected[map_name]
    need(binding["current_successful_input"] == files[map_name]
         and adoption["current_successful_input"] == files[map_name], "ACTUAL_MAP_BINDING")
    terminal, report, patches, plan = (I.parsed(selected[n]) for n in
                                      ("terminal.json",report_name,patch_name,"candidate-plan.json"))
    need(terminal["status"] == "SUCCESS" and terminal["native_commands"] == 0
         and terminal["refs_changed"] is False, "ACTUAL_SUCCESS_TERMINAL")
    need(terminal["outputs"] == {n:p for n,p in files.items() if n != "terminal.json"},
         "ACTUAL_TERMINAL_COMPLETE_OUTPUTS")
    need(report["before"] == files[before_name] and report["after"] == files[map_name]
         and report["whole_manifest_inverse"] is True
         and report["historical_approval_records"] == 227
         and report["unchanged_preservation_receipt"] == RECEIPT_PIN
         and report["repository_mutated"] is False and report["git_objects_created"] is False
         and report["refs_changed"] is False and report["native_commands"] == 0
         and report["actual_candidate"] is None, "ACTUAL_SOURCE_REPORT_SCOPE")
    need(report["output_identities_before_report"] ==
         {n:p for n,p in files.items() if n not in {report_name,"terminal.json"}},
         "ACTUAL_REPORT_COMPLETE_OUTPUTS")
    need(report["candidate_plan"] == files["candidate-plan.json"]
         and plan["base_commit"] == profile["source_base"]["commit"]
         and plan["base_tree"] == profile["source_base"]["tree"]
         and plan["operation"]["path"] == MANIFEST
         and plan["operation"]["action"] == "M"
         and plan["operation"]["after"] == files[map_name], "INPUT_PLAN_JOIN")
    verify_input_plan(I,plan,profile["source_base"],files[map_name])
    need(patches["before"] == files[before_name] and patches["after"] == files[map_name]
         and patches["coordinate_unit"] == "original UTF-8 bytes"
         and patches["whole_inverse"] is True, "INPUT_PATCH_METADATA")
    need(E.forward(before,patches["forward"]) == after
         and L.restore_edits(after,patches["forward"]) == before, "INPUT_WHOLE_INVERSE")
    doc = I.parsed(after)
    need(doc.get("schema_version") == 1 and doc.get("base_commit") == BASELINE
         and isinstance(doc.get(PRESERVED_KEY),dict), "GENUINE_POST14D_CONTINUATION")
    if profile["input_kind"] == "post14d":
        need(adoption["source_program"] == profile["input_producer"]["program"]
             and terminal["schema"] == "p196.post14d.terminal.v1"
             and terminal["actual_export_authenticated"] is True
             and report["schema"] == "p196.post14d.integration-report.v1"
             and report["status"] == "EXACT_INTEGRATED_SOURCE_EXPORT_ONLY"
             and report["context"]["specification"] == SPEC_PIN
             and source_tuple(report["context"]["target"]) == profile["source_base"]
             and report["whole_source_pairs"] == 7
             and report["delta"] == {"added":5560,"modified":7,"deleted":0}
             and doc[PRESERVED_KEY]["source_context"] == report["context"], "FIXED_POST14D_INPUT")
    else:
        need(adoption["source_program"] == self_pin
             and terminal["schema"] == "p196.ledger-append.terminal.v1"
             and terminal["genuine_input_authenticated"] is True
             and report["schema"] == "p196.ledger-append.report.v1"
             and report["status"] == "EXACT_APPEND_EXPORT_ONLY"
             and report["helper"] == self_pin
             and report["table"] == profile["predecessor_table"]
             and report["source_target"] == profile["source_base"], "PREVIOUS_GENERIC_APPEND_INPUT")
        old_key = "accepted_intake_append_" + profile["predecessor_table"]["git_blob"]
        need(old_key in doc and doc[old_key]["table"] == profile["predecessor_table"]
             and doc[old_key]["source_target"] == profile["source_base"],
             "PREVIOUS_CONTINUATION_EXACT_JOIN")
        need(all(h["old"] == "" for h in patches["forward"]), "PREVIOUS_APPEND_ONLY")
    return after, {"binding":identity(binding_raw),"Root_DATA_adoption":identity(adoption_raw),
                   "input_kind":profile["input_kind"],"input_map":files[map_name],
                   "complete_input_files":files,"source_target":profile["source_base"],
                   "input_whole_inverse":True,"input_candidate_tree":plan["tree"],
                   "original_gate_or_native_credit_transferred":False}


def metadata_api():
    return types.SimpleNamespace(authenticate=authenticate, identity=identity,
        source_tuple=source_tuple, pin=pin, digest=digest, read_file=read_file,
        FILE_CAP=FILE_CAP, RECEIPT_PIN=RECEIPT_PIN, MANIFEST=MANIFEST)

def metadata_read(root, name, expected, budget, cap=FILE_CAP):
    name = safe_path(name)
    need(type(cap) is int and 0 <= cap <= FILE_CAP, "METADATA_READ_CAP")
    path = root/name
    current = root
    for component in name.split("/"):
        current = current/component
        need(not current.is_symlink(), "METADATA_INPUT_PARENT_SYMLINK")
    need(path.resolve(strict=True).is_relative_to(root.resolve(strict=True)),
         "METADATA_INPUT_ROOT_ESCAPE")
    need(pin(expected)["bytes"] <= cap, "METADATA_DECLARED_FILE_CAP")
    raw = read_file(path,cap)
    authenticate(raw,expected,"metadata input/"+name)
    budget["bytes"] += len(raw)
    budget["files"] += 1
    need(budget["bytes"] <= TOTAL_CAP and budget["files"] <= 32,
         "METADATA_COMPLETE_INPUT_BUDGET")
    return raw

def metadata_phase(I, raw, stdout, stderr, suffix):
    phase = I.parsed(raw)
    label = phase.get("label")
    need(isinstance(label,str) and safe_path(label)==label and "/" not in label
         and label.endswith(suffix), "METADATA_PHASE_LABEL")
    need(type(phase.get("exit_code")) is int and phase["exit_code"]==0
         and phase.get("status")=="PASS" and phase.get("failure") is None
         and phase.get("spawn_outcome")=="PROCESS_RETURNED"
         and phase.get("stream_complete") is True and phase.get("overflow") is False
         and phase.get("cleanup",{}).get("complete") is True
         and not phase["cleanup"].get("survivors") and not phase["cleanup"].get("errors"),
         "METADATA_COMPLETE_ACTUAL_PROCESS")
    need(set(phase.get("streams",{}))=={"stdout","stderr"}, "METADATA_BOTH_STREAMS")
    parents = []
    for name,body in (("stdout",stdout),("stderr",stderr)):
        row = phase["streams"][name]
        original = PurePosixPath(row["path"])
        need(original.name==label+"."+name and len(body)<=67108864,
             "METADATA_ORIGINAL_STREAM_PATH")
        authenticate(body,row["identity"],"actual complete "+suffix+"/"+name)
        parents.append(str(original.parent))
    need(parents[0]==parents[1], "METADATA_ORIGINAL_STREAM_PARENT")
    return {"identity":identity(raw),"complete_record":phase,
            "scope":"Same-job child process, complete stdout/stderr and cleanup; no native acceptance."}


def metadata_component_source(I, root, profile, budget):
    selected = profile.get("input_producer",{}).get("component_history")
    need(selected == METADATA_COMPONENT, "EXACT_METADATA_COMPONENT_SELECTION")
    source_raw = metadata_read(root,selected["adoption_file"],selected["Root_source_adoption"],
                               budget,1048576)
    source = I.parsed(source_raw)
    need(source.get("schema")=="p196.Root-nine-A-four-M-runtime-source-review.v1"
         and source.get("status")=="ACCEPTED_SOURCE_ONLY_PENDING_OWNED_EXECUTION_AND_ACTUAL_GATES"
         and source.get("owner_agent_id")==879
         and source.get("source")==selected["source"]
         and source.get("complete_derivation_SOURCE")==selected["derivation"],
         "GENUINE_METADATA_COMPONENT_SOURCE")
    current = source["current_operative"]
    for name, expected in METADATA_LIBRARIES.items():
        need(current.get("bundle/"+name)==expected, "SOURCE_LITERAL_METADATA_LIBRARY:"+name)
    need(current.get("bundle/test_compose_metadata_owners.py")==selected["tests"]
         and current.get("bundle/metadata-selection.json")==selected["selection"]
         and source.get("required_owned_cases")=={"append":22,"wrapper":23,"metadata":31,"guard":12,"total":88}
         and all(source.get(k) is None for k in ("current_Python","current_runtime","current_candidate",
                    "canonical_gates","native_acceptance","execution_authority")),
         "SOURCE_IS_NOT_RUNTIME_DATA")
    selection_raw = metadata_read(root,selected["selection_file"],selected["selection"],budget,2097152)
    selection = I.parsed(selection_raw)
    need(selection.get("schema")=="p196.exact-metadata-owner-selection.v1"
         and selection.get("authority") is None and selection.get("native_acceptance") is None
         and selection.get("owner_report") is None and selection.get("owner_admission") is None
         and selection["final_physical_target"]==profile["source_base"]
         and selection["append_table"]==profile["predecessor_table"]
         and selection["original_DATA"]==selected["original_DATA"]
         and selection["registration_constructor"]==METADATA_LIBRARIES["register_exact_metadata.py"]
         and selection["owner_inspector"]==METADATA_LIBRARIES["inspect_metadata_owner.py"],
         "METADATA_SELECTION_EXACT_CURRENT_SCOPE")
    need(selection["final_physical_target"]==source["selected_domain"]["metadata_target"]
         and selection["append_source_target"]==source["selected_domain"]["A_target"]
         and selection["append_table"]==source["selected_domain"]["complete_table"]
         and selection["current_successful_input"]==source["selected_domain"]["current_successful_input"],
         "METADATA_SOURCE_SELECTION_TARGETS")
    original_raw = metadata_read(root,selected["original_DATA_file"],selected["original_DATA"],budget,1048576)
    original = I.parsed(original_raw)
    need(original.get("schema")=="p196.Root-ledger-input-DATA.v1"
         and original.get("status")=="ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT"
         and original.get("author")=="/root"
         and original.get("current_successful_input")==selection["current_successful_input"]
         and original.get("actual_source_process_complete") is True
         and type(original.get("actual_source_process_exit")) is int
         and original["actual_source_process_exit"]==0
         and original.get("native_acceptance") is None, "ORIGINAL_DATA_LITERAL_SCOPE")
    return selection, source

def metadata_current_source(I, component, source_raw, adoption_raw):
    """The old 88-case record is a component proof; the current grant is a distinct 95-case source."""
    authenticate(source_raw,METADATA_PRODUCER["source"],"complete current95 consumed SOURCE")
    authenticate(adoption_raw,METADATA_PRODUCER["Root_source_adoption"],"genuine current95 Root SOURCE")
    view,adoption=I.parsed(source_raw),I.parsed(adoption_raw)
    cases={"append":22,"wrapper":30,"metadata":31,"guard":12,"total":95}
    need(adoption.get("schema")=="p196.Root-ledger-custody-hydration-source-adoption.v1"
         and adoption.get("status")=="ROOT_SOURCE_ACCEPTED_CURRENT95_RUNTIME_PENDING"
         and adoption.get("reviewer")=="/root" and adoption.get("source")==METADATA_PRODUCER["source"]
         and adoption.get("current_operative")==METADATA_PRODUCER["current_operative"]
         and adoption.get("required_cases")==cases
         and adoption.get("scope")==component["selected_domain"]
         and adoption.get("bootstrap_direct_source") is True and adoption.get("bundle_files")==41,
         "GENUINE_CURRENT95_SOURCE_JOIN")
    need(view.get("schema")=="p196.ledger-append.runtime.SOURCE.v1"
         and view.get("required_actual_cases")==cases
         and view.get("current_operative")==adoption["current_operative"]
         and view.get("selected_domain")==adoption["scope"]
         and isinstance(view.get("bundle_files"),dict) and len(view["bundle_files"])==41,
         "CURRENT95_COMPLETE_RUNTIME_VIEW")
    bundle=view["bundle_files"]
    for name,value in METADATA_PRODUCER["current_operative"].items():
        need(bundle.get(name)==value,"CURRENT95_OPERATIVE_BUNDLE:"+name)
        records=[r for r in view["records"] if r.get("identity")==value]
        need(len(records)==1 and isinstance(records[0].get("raw"),str),"CURRENT95_WHOLE_OPERATIVE:"+name)
        authenticate(records[0]["raw"].encode("utf-8"),value,"current95 "+name)
    for name,value in METADATA_LIBRARIES.items():
        need(bundle.get(name)==value and component["current_operative"].get("bundle/"+name)==value,
             "CURRENT95_LITERAL_COMPONENT:"+name)
    need(bundle.get("test_compose_metadata_owners.py")==METADATA_PRODUCER["tests"]
         and bundle.get("metadata-selection.json")==METADATA_PRODUCER["selection"]
         and bundle.get("append_accepted_ledger.py")=={"bytes":43045,
             "sha256":"efa9d82b65312c437a71c06a4b3d932d0a9183074c3457965530c01b7e2ac321",
             "git_blob":"6e3fdb3f2a1ee1879db56a8ef9f1a1394b6b6949"},
         "CURRENT95_EXACT_SHARED_PRODUCER_PROGRAMS")
    need(component["required_owned_cases"]=={"append":22,"wrapper":23,"metadata":31,"guard":12,"total":88}
         and cases!=component["required_owned_cases"],"DISTINCT_OLD88_AND_CURRENT95")
    need(all(adoption.get(k) is None for k in ("current_Python","current_Git_fixtures",
             "current_runtime","candidate","native_acceptance","authority"))
         and all(view.get(k) is None for k in ("current_Python","current_Git_fixture_outcomes",
             "current_runtime","current_candidate","canonical_gates","native_acceptance","INPUT",
             "authority","activation")),"CURRENT95_SOURCE_IS_NOT_DATA")
    return {"component":component,"current":adoption,"consumed_source":view}

def metadata_source(I, root, profile, budget):
    need(profile.get("input_producer")==METADATA_PRODUCER,"EXACT_CURRENT95_METADATA_PRODUCER")
    contract=profile.get("metadata_input_contract")
    need(isinstance(contract,dict) and set(contract)=={"file","identity"}
         and contract["file"]=="metadata-input-contract.json","EXACT_METADATA_EXTENSION_CONTRACT")
    contract_raw=metadata_read(root,contract["file"],contract["identity"],budget,1048576)
    extension=I.parsed(contract_raw)
    need(extension.get("schema")=="p196.metadata-current95.input-extension-contract.v1"
         and extension.get("current_bounds")==LIMITS
         and extension.get("literal_append_contract")==profile["source_contract"]
         and extension.get("producer")==METADATA_PRODUCER
         and extension.get("transport")==profile["metadata_transport"]
         and extension.get("adapter")==identity(read_file(Path(__file__),262144))
         and extension.get("current_Python") is None and extension.get("authority") is None,
         "WHOLE_METADATA_EXTENSION_CONTRACT")
    selection,component=metadata_component_source(I,root,profile,budget)
    source_raw=metadata_read(root,METADATA_PRODUCER["source_file"],METADATA_PRODUCER["source"],
                             budget,2097152)
    adoption_raw=metadata_read(root,METADATA_PRODUCER["adoption_file"],
                              METADATA_PRODUCER["Root_source_adoption"],budget,1048576)
    return selection,metadata_current_source(I,component,source_raw,adoption_raw)

def metadata_libraries(root, budget):
    result = []
    for index,(name,expected) in enumerate(METADATA_LIBRARIES.items()):
        raw = metadata_read(root,name,expected,budget,1048576)
        mod = types.ModuleType("_p196_metadata_admission_literal_"+str(index))
        mod.__file__ = str(root/name)
        sys.modules[mod.__name__] = mod
        exec(compile(raw,mod.__file__,"exec"),mod.__dict__)
        result.append(mod)
    return tuple(result)

def metadata_producer_adoption(I, root, profile):
    selection,chain=metadata_source(I,root,profile,{"bytes":0,"files":0})
    return {"program":METADATA_PRODUCER["program"],"tests":METADATA_PRODUCER["tests"],
            "required_python_cases":31,"required_case_counts":chain["current"]["required_cases"],
            "source":METADATA_PRODUCER["source"],"selected_Root_DATA":METADATA_PRODUCER["current_DATA"],
            "Root_source_adoption":METADATA_PRODUCER["Root_source_adoption"],
            "component_history":{k:METADATA_COMPONENT[k] for k in
                                 ("source","derivation","Root_source_adoption")},
            "selection":METADATA_PRODUCER["selection"],
            "predicate_libraries":METADATA_LIBRARIES,
            "qualification":"Current95 source and exact literal component history only. Complete typed gzip Git custody, all eight original metadata outputs, actual same-job receipts and separate genuine Root DATA are mandatory."}


def metadata_data_scope(I, profile, profile_pin, binding_raw, adoption_raw, source):
    binding = I.parsed(binding_raw)
    need(binding.get("schema")=="p196.ledger-append.input-binding.v1"
         and binding.get("status")=="ROOT_SELECTED_COMPLETE_SUCCESSFUL_LEDGER_INPUT"
         and binding.get("profile")==profile_pin
         and binding.get("input_kind")==profile["input_kind"]=="metadata-owner-composition"
         and binding.get("source_base")==profile["source_base"]
         and binding.get("source_target")==profile["source_target"]
         and binding.get("execution_authority") is None, "METADATA_EXACT_INPUT_BINDING")
    need(binding.get("Root_DATA_adoption")==METADATA_PRODUCER["current_DATA"],
         "METADATA_FIXED_CURRENT95_DATA")
    authenticate(adoption_raw,METADATA_PRODUCER["current_DATA"],"genuine metadata DATA")
    adoption = I.parsed(adoption_raw)
    need(adoption.get("schema")=="p196.Root-ledger-input-DATA.v1"
         and adoption.get("status")=="ACCEPTED_COMPLETE_SUCCESSFUL_LEDGER_SOURCE_EXPORT"
         and adoption.get("author")=="/root"
         and adoption.get("input_kind")=="metadata-owner-composition"
         and adoption.get("source_program")==METADATA_PRODUCER["program"]
         and adoption.get("source_target")==profile["source_base"]
         and type(adoption.get("actual_source_process_exit")) is int
         and adoption["actual_source_process_exit"]==0
         and adoption.get("actual_source_process_complete") is True
         and adoption.get("native_acceptance") is None
         and adoption.get("producer_SOURCE")==METADATA_PRODUCER["source"]
         and adoption.get("producer_SOURCE_adoption")==METADATA_PRODUCER["Root_source_adoption"]
         and adoption.get("execution_authority") is None
         and adoption.get("preservation",{}).get("original_owner_category")=="undeclared"
         and adoption["preservation"].get("original_owner_established") is False
         and adoption["preservation"].get("existing_registration_owner_continues") is True
         and adoption["preservation"].get("registration_rerun_authorized") is False,
         "METADATA_GENUINE_COMPLETE_DATA")
    files = binding.get("source_input_files")
    need(isinstance(files,dict) and set(files)==METADATA_FILES
         and adoption.get("source_input_files")==files, "METADATA_ACTUAL_EIGHT_FILE_DOMAIN")
    receipts = binding.get("metadata_receipts")
    bridge = adoption.get("metadata_composition")
    need(isinstance(bridge,dict)
         and bridge.get("schema")=="p196.metadata-owner-input-custody.v1"
         and bridge.get("producer_source_adoption")==METADATA_PRODUCER["Root_source_adoption"]
         and bridge.get("consumed_source")==METADATA_PRODUCER["source"]
         and bridge.get("component_history")=={k:METADATA_COMPONENT[k] for k in
             ("source","derivation","Root_source_adoption")}
         and bridge.get("selection")==METADATA_PRODUCER["selection"]
         and bridge.get("original_DATA")==METADATA_PRODUCER["original_DATA"]
         and bridge.get("owned_cases")==source["current"]["required_cases"]
         and bridge.get("owned_cases_complete") is True
         and bridge.get("native_acceptance") is None, "METADATA_TYPED_ROOT_CUSTODY_JOIN")
    need(isinstance(receipts,dict) and set(receipts)==METADATA_RECEIPTS
         and bridge.get("source_receipts")==receipts, "METADATA_COMPLETE_RECEIPT_DOMAIN")
    for value in list(files.values())+list(receipts.values()): pin(value)
    need(sum(p["bytes"] for p in files.values())+sum(p["bytes"] for p in receipts.values())<=TOTAL_CAP,
         "METADATA_DECLARED_TOTAL_CAP")
    need(binding.get("current_successful_input")==files["composed.manifest.json"]
         and adoption.get("current_successful_input")==files["composed.manifest.json"],
         "METADATA_TRUE_COMPOSED_MAP")
    job = bridge.get("same_job")
    need(isinstance(job,dict) and set(job)=={"run_id","run_attempt","job_id","activation_commit"}
         and all(type(job.get(k)) is int and job[k]>0 for k in ("run_id","run_attempt","job_id"))
         and digest(job.get("activation_commit"),40), "METADATA_EXACT_ACTUAL_JOB")
    need(bridge.get("metadata_phase")==receipts["metadata-phase.json"]
         and bridge.get("append_phase")==receipts["append-phase.json"]
         and bridge.get("registration_binding")==receipts["registration-binding.json"]
         and receipts["registration-binding.json"]==source["component"]["preserved_inputs"]["registration_binding"],
         "METADATA_SAME_JOB_RECEIPT_BINDINGS")
    return files, receipts, adoption, bridge

def metadata_registration(I,C,R,P,selection,receipts):
    raw = receipts["registration-binding.json"]
    binding = I.parsed(raw)
    need(binding.get("schema")=="p196.exact-metadata-registration-binding.v1"
         and binding.get("status")=="ROOT_SELECTED_EXACT_UNDECLARED_REGISTRATION"
         and binding.get("selection")==METADATA_PRODUCER["selection"]
         and binding.get("original_DATA")==selection["original_DATA"]
         and binding.get("input_ledger")==selection["current_successful_input"]
         and binding.get("subject")==R.SUBJECT
         and binding.get("registration_constructor")==METADATA_LIBRARIES["register_exact_metadata.py"]
         and binding.get("registration_admission")==selection["selected_registration_admission"]["identity"]
         and binding.get("owner_report")==selection["registration_original_observation"]["identity"]
         and binding.get("original_owner_category")=="undeclared"
         and binding.get("original_owner_established") is False
         and binding.get("execution_authority") is None, "METADATA_ORIGINAL_REGISTRATION_BINDING")
    chosen = dict(selection,owner_report=binding["owner_report"],
                  owner_admission=binding["registration_admission"])
    observation = selection["registration_original_observation"]["complete_utf8"].encode("utf-8")
    admission = selection["selected_registration_admission"]["complete_utf8"].encode("utf-8")
    evidence = R.admitted_registration(metadata_api(),I,P,chosen,observation,admission)
    need(evidence["original_owner_category"]=="undeclared"
         and evidence["original_owner_established"] is False, "METADATA_ORIGINAL_OBSERVATION_LITERAL")
    return {"binding":identity(raw),"owner_report":binding["owner_report"],
            "registration_admission":binding["registration_admission"],"subject":R.SUBJECT,
            "original_owner_category":"undeclared","original_owner_established":False}


def metadata_prior_append(I, profile, selection, report, files, receipts):
    old = report["context"]["same_job_append"]
    pins = old.get("files")
    need(isinstance(pins,dict) and set(pins)==APPEND_FILES,
         "METADATA_PRIOR_EIGHT_APPEND_IDENTITIES")
    for value in pins.values(): pin(value)
    terminal = I.parsed(receipts["append-terminal.json"])
    prior = I.parsed(receipts["append-report.json"])
    plan = I.parsed(receipts["append-candidate-plan.json"])
    for name,key in (("terminal.json","append-terminal.json"),
                     ("append-report.json","append-report.json"),
                     ("candidate-plan.json","append-candidate-plan.json")):
        authenticate(receipts[key],pins[name],"same-job prior append/"+name)
    need(old.get("terminal")==pins["terminal.json"] and old.get("report")==pins["append-report.json"]
         and old.get("input_inverse") is True and old.get("same_job_append_complete") is True
         and old.get("native_acceptance") is None, "METADATA_PRIOR_APPEND_CUSTODY")
    phase = metadata_phase(I,receipts["append-phase.json"],receipts["append-stdout.txt"],
                           receipts["append-stderr.txt"],"-accepted-ledger-append")
    need(old.get("phase")==phase, "METADATA_SAME_JOB_PRIOR_PHASE")
    need(terminal.get("schema")=="p196.ledger-append.terminal.v1"
         and terminal.get("status")=="SUCCESS" and terminal.get("genuine_input_authenticated") is True
         and terminal.get("native_commands")==0 and terminal.get("refs_changed") is False
         and terminal.get("outputs")=={n:p for n,p in pins.items() if n!="terminal.json"},
         "METADATA_PRIOR_TERMINAL")
    need(prior.get("schema")=="p196.ledger-append.report.v1"
         and prior.get("status")=="EXACT_APPEND_EXPORT_ONLY"
         and prior.get("helper")==selection["append_helper"]
         and prior.get("profile")==selection["append_profile"]
         and prior.get("table")==selection["append_table"]==profile["predecessor_table"]
         and prior.get("source_target")==selection["append_source_target"]
         and prior.get("before")==pins["input.manifest.json"]==selection["current_successful_input"]
         and prior.get("after")==pins["appended.manifest.json"]==files["input.manifest.json"]
         and prior.get("whole_manifest_inverse") is True and prior.get("whole_old_bytes_preserved") is True
         and prior.get("historical_approval_records")==227
         and prior.get("unchanged_preservation_receipt")==RECEIPT_PIN
         and prior.get("repository_mutated") is False and prior.get("git_objects_created") is False
         and prior.get("refs_changed") is False and prior.get("native_commands")==0
         and prior.get("actual_candidate") is None
         and prior.get("input_custody",{}).get("Root_DATA_adoption")==selection["original_DATA"],
         "METADATA_PRIOR_REPORT_SCOPE")
    need(prior.get("output_identities_before_report")==
         {n:p for n,p in pins.items() if n not in {"append-report.json","terminal.json"}}
         and prior.get("candidate_plan")==pins["candidate-plan.json"],
         "METADATA_PRIOR_COMPLETE_OUTPUT_MAP")
    need(plan["operation"]["action"]=="M" and plan["operation"]["path"]==MANIFEST
         and plan["operation"]["after"]==pins["appended.manifest.json"],"METADATA_PRIOR_PLAN_OPERATION")
    verify_input_plan(I,plan,selection["append_source_target"],pins["appended.manifest.json"])
    need(I.parsed(receipts["append-stdout.txt"])==
         {"status":"EXACT_APPEND_EXPORT_ONLY","manifest_after":pins["appended.manifest.json"],
          "candidate_tree":plan["tree"],"current_native":None}, "METADATA_PRIOR_STDOUT")
    return old


def metadata_owner_stages(I,E,L,C,R,selection,tables,before,after,patches,accounting,pairs,report):
    A = metadata_api()
    need(patches.get("schema")=="p196.exact-metadata-owner.whole-correspondence.v1"
         and patches.get("before")==identity(before) and patches.get("after")==identity(after)
         and patches.get("coordinate_unit")=="original UTF-8 bytes"
         and patches.get("whole_inverse") is True and patches.get("selected_owner_rows_only") is True,
         "METADATA_PATCH_HEADER")
    stages = patches.get("stages")
    names = ["exact-one-path-registration"]+[t["stage"] for t in tables]+["metadata-owner-provenance"]
    need(isinstance(stages,list) and len(stages)==6 and [s.get("stage") for s in stages]==names,
         "METADATA_SIX_ORDERED_INVERSES")
    need(accounting.get("schema")=="p196.exact-metadata-owner.row-accounting.v1"
         and accounting.get("selection")==report["selection"]
         and accounting.get("preserved_approval_records")==227
         and accounting.get("original_A_rows_other_than_README_literal") is True
         and len(accounting.get("stages",[]))==4,"METADATA_OWNER_ACCOUNTING")
    need(len(pairs)==4, "METADATA_FOUR_COMPLETE_BODY_PAIRS")
    for index,(table,pair) in enumerate(zip(tables,pairs)):
        operation = C.table_operation(table)
        need(set(pair)=={"path","before","after","complete_before_utf8","complete_after_utf8",
                         "forward","whole_inverse"} and pair["path"]==C.STAGE_PATHS[index]
             and pair["before"]==operation["before_identity"]
             and pair["after"]==operation["after_identity"] and pair["whole_inverse"] is True,
             "METADATA_BODY_PAIR_SCOPE")
        b,a = pair["complete_before_utf8"].encode("utf-8"),pair["complete_after_utf8"].encode("utf-8")
        h = C.metadata_body_inverse(A,E,L,table,b,a)
        need(pair["forward"]==[h],"METADATA_LITERAL_BODY_INVERSE")
    need(pairs[0]["complete_after_utf8"]==pairs[2]["complete_before_utf8"]
         and pairs[2]["complete_after_utf8"]==pairs[3]["complete_before_utf8"],
         "METADATA_REPEATED_LANGUAGE_BODY_CHAIN")
    initial = I.parsed(before)
    key = "accepted_exact_metadata_owner_composition"
    old_key = "accepted_intake_append_"+selection["append_table"]["git_blob"]
    need(initial.get("schema_version")==1 and initial.get("base_commit")==BASELINE
         and isinstance(initial.get(PRESERVED_KEY),dict) and key not in initial
         and initial.get(old_key,{}).get("table")==selection["append_table"]
         and initial[old_key].get("source_target")==selection["append_source_target"],
         "METADATA_TRUE_PRIOR_A_CONTINUATION")
    approvals,prior_record,initial_keys = initial[PRESERVED_KEY],initial[old_key],set(initial)
    registration = accounting["registration"]
    index = len(initial["new_files"])
    expected_registration = {"stage":"exact-one-path-registration","path":R.SUBJECT,
        "owner_rows":[{"collection":"new_files","index":index,"before":None,
                      "after":R.ROW,"operation":"append"}],
        "original_owner_category":"undeclared","original_owner_established":False,
        "derived_owner_category":"new_files","physical_delta":{"added":0,"modified":0,"deleted":0},
        "physical_file_count":selection["derived_files"],"whole_old_ledger_bytes_retained":True,
        "original_input_ledger":selection["current_successful_input"],
        "original_owner_report":R.CONTRACT["owner_report"],
        "Root_registration_admission":selection["selected_registration_admission"]["identity"],
        "query_receipt":R.CONTRACT["query_receipt"],"query_terminal":R.TERMINAL_PIN,
        "path_membership_packet":R.CONTRACT["path_membership_packet"]}
    need(registration==expected_registration and report["context"]["registration_accounting"]==registration,
         "METADATA_EXACT_REGISTRATION_ACCOUNT")
    del initial
    current = before
    for number,stage in enumerate(stages):
        authenticate(current,stage["before"],"whole metadata stage before")
        need(stage.get("coordinate_unit")=="original UTF-8 bytes"
             and stage.get("whole_inverse") is True and isinstance(stage.get("forward"),list),
             "METADATA_STAGE_INVERSE_HEADER")
        text,doc,locations,arrays,close = E.parse_manifest(current)
        need(doc[PRESERVED_KEY]==approvals and doc[old_key]==prior_record,
             "METADATA_PRIOR_APPROVAL_AND_A_RECORD_LITERAL")
        if number==0:
            migration=L.PhysicalMigration(Path("."),doc)
            owners=C.selected_rows(doc,locations,text,migration,R.SUBJECT)
            need(not any(owners.values()) and migration.original_path(R.SUBJECT)==R.SUBJECT,
                 "METADATA_REGISTRATION_PREEXISTING_OWNER_REFUSAL")
            spans=E.array_splices(text,"new_files",locations["new_files"],arrays["new_files"],
                                  {},set(),[R.ROW])
            need(len(spans)==1, "METADATA_ONE_REGISTRATION_INSERTION")
            start,end,body,role=spans[0]
            need(not text[start:end].strip() and body.endswith("\n  "),
                 "METADATA_REGISTRATION_WHITESPACE_ONLY")
            expected=E.byte_patches(current,text,[(start,start,body[:-3],role)])
            need(len(expected)==1 and expected[0]["old"]=="", "METADATA_REGISTRATION_OLD_BYTES")
        elif number<=4:
            table=tables[number-1];operation=C.table_operation(table)
            account=accounting["stages"][number-1]
            need(account.get("stage")==stage["stage"] and account.get("path")==operation["path"]
                 and account.get("source_base")==table["source_base"]
                 and account.get("source_target")==table["source_target"]
                 and account.get("physical_delta")=={"changed":[operation["path"]],"added":0,
                    "modified":1,"deleted":0,"before_files":selection["derived_files"],
                    "after_files":selection["derived_files"]}, "METADATA_EXACT_OWNER_STAGE_SCOPE")
            owners=account.get("owner_rows")
            need(isinstance(owners,list) and len(owners)==1, "METADATA_ONE_EXISTING_NEW_FILE_OWNER")
            owner=owners[0]; at=owner.get("index")
            need(owner.get("collection")=="new_files" and owner.get("operation")=="replace"
                 and type(at) is int and 0<=at<len(doc["new_files"])
                 and doc["new_files"][at]==owner.get("before"),"METADATA_CURRENT_OWNER_ROW")
            selected=C.selected_rows(doc,locations,text,L.PhysicalMigration(Path("."),doc),operation["path"])
            need(not selected["moves"] and not selected["edits"]
                 and len(selected["new_files"])==1
                 and selected["new_files"][0]["pointer"]==["new_files",at]
                 and selected["new_files"][0]["row"]==owner["before"],
                 "METADATA_UNIQUE_RECORDED_CURRENT_OWNER")
            prior=owner["before"];updated=dict(prior)
            ap,bp=operation["after_identity"],operation["before_identity"]
            need(prior.get("path")==operation["path"] and prior.get("mode")=="100644"
                 and prior.get("blob")==bp["git_blob"]
                 and all(k not in prior or prior[k]==bp[k] for k in ("bytes","sha256")),
                 "METADATA_CURRENT_OWNER_IDENTITY")
            updated.update(blob=ap["git_blob"],bytes=ap["bytes"],sha256=ap["sha256"])
            need(owner.get("after")==updated,"METADATA_ONLY_CURRENT_IDENTITY_REPLACED")
            if operation["path"]==R.SUBJECT:
                need(at==index,"METADATA_SAME_REGISTERED_LANGUAGE_OWNER")
            else:
                need(prior==table["exact_prior_A_row"]["value"]
                     and updated==table["current_canonical_row"],"METADATA_LITERAL_README_OWNER")
            expected=E.byte_patches(current,text,E.array_splices(text,"new_files",locations["new_files"],
                     arrays["new_files"],{at:updated},set(),[]))
        else:
            continuation={"schema":"p196.exact-metadata-owner-continuation.v1",
                "status":"EXACT_METADATA_SOURCE_EXPORT_CURRENT_GATES_PENDING",
                "input_map":report["registration_derived_input"],
                "metadata_stages":accounting["stages"],"context":report["context"],
                "original_A_tables_unchanged":True,"accepted_post14d_integration_literal":True,
                "historical_approval_records":227,"native_acceptance":None,"canonical_gate_result":None}
            insertion=",\n  "+json.dumps(key)+": "+json.dumps(continuation,ensure_ascii=False,indent=2,
                     allow_nan=False).replace("\n","\n  ")+"\n"
            expected=E.byte_patches(current,text,[(close,close,insertion,"top-level/"+key)])
            need(len(expected)==1 and expected[0]["old"]=="","METADATA_ONE_PROVENANCE_INSERTION")
        need(stage["forward"]==expected,"METADATA_ONLY_RECORDED_OWNER_BYTE_SPANS")
        newer=E.forward(current,stage["forward"])
        authenticate(newer,stage["after"],"whole metadata stage after")
        need(len(newer)<=FILE_CAP and L.restore_edits(newer,stage["forward"])==current,
             "METADATA_COMPLETE_STAGE_FORWARD_INVERSE")
        if number==0:
            need(identity(newer)==report["registration_derived_input"],
                 "METADATA_ACTUAL_REGISTERED_INPUT")
        current=newer
    need(current==after,"METADATA_EXACT_FINAL_AFTERIMAGE")
    inverse=after
    for stage in reversed(stages):
        authenticate(inverse,stage["after"],"metadata reverse after")
        inverse=L.restore_edits(inverse,stage["forward"])
        authenticate(inverse,stage["before"],"metadata reverse before")
    need(inverse==before,"METADATA_COMPLETE_SIX_STAGE_INVERSE")
    final=I.parsed(after)
    need(set(final)==initial_keys|{key} and final[key]["metadata_stages"]==accounting["stages"]
         and final[PRESERVED_KEY]==approvals and final[old_key]==prior_record,
         "METADATA_EXACT_TOP_LEVEL_CONTINUATION")
    return {"whole_six_stage_inverse":True,"original_owner_category":"undeclared",
            "original_owner_established":False,"registration_row":R.ROW,
            "registration_index":index,"final_language_owner":accounting["stages"][-1]["owner_rows"][0],
            "whole_body_pairs":4,"preserved_approval_records":227,
            "previous_A_continuation":old_key,"metadata_continuation":key}


def metadata_transport_selection(profile, profile_pin, binding_raw, adoption_raw, files, receipts, bridge):
    transport=profile.get("metadata_transport")
    need(isinstance(transport,dict) and set(transport)=={"schema","reader","reader_file","limits"}
         and transport["schema"]=="p196.metadata-input.gzip-Git-transport.v1"
         and transport["reader_file"]=="restore_metadata_custody.py"
         and transport["limits"]==METADATA_TRANSPORT_LIMITS,"EXACT_TYPED_GZIP_TRANSPORT")
    pin(transport["reader"])
    custody=bridge.get("git_custody")
    keys={"schema","custody","candidate","catalog","catalog_files","catalog_parts","selected_files"}
    need(isinstance(custody,dict) and set(custody)==keys
         and custody["schema"]=="p196.metadata-composition.Git-custody-input.v1",
         "TYPED_METADATA_GIT_CUSTODY_SCHEMA")
    location=custody["custody"]
    need(isinstance(location,dict) and set(location)=={"commit","tree","ordered_parents"}
         and source_tuple(location)=={k:location[k] for k in ("commit","tree")},
         "EXACT_CUSTODY_COMMIT_AND_TREE")
    candidate=custody["candidate"]
    need(isinstance(candidate,dict)
         and set(candidate)=={"commit","tree","ordered_parents","operation","ref_updated",
                              "source_inverse","native_acceptance"}
         and source_tuple(candidate)=={k:candidate[k] for k in ("commit","tree")}
         and candidate["ordered_parents"]==[profile["source_base"]["commit"]]
         and location["ordered_parents"]==[candidate["commit"]]
         and candidate["source_inverse"] is True and candidate["ref_updated"] is False
         and candidate["native_acceptance"] is None,"ACTUAL_METADATA_CANDIDATE_REQUIRED")
    operation=candidate["operation"]
    need(isinstance(operation,dict) and set(operation)=={"action","path","mode","before","after"}
         and operation["action"]=="M" and operation["path"]==MANIFEST and operation["mode"]=="100644"
         and operation["after"]==files["composed.manifest.json"],"CUSTODY_ACTUAL_MAP_OPERATION")
    pin(operation["before"]);pin(operation["after"]);pin(custody["catalog"])
    need(0<custody["catalog"]["bytes"]<=METADATA_TRANSPORT_LIMITS["catalog_bytes"]
         and type(custody["catalog_files"]) is int and 1<=custody["catalog_files"]<=2048
         and type(custody["catalog_parts"]) is int and 1<=custody["catalog_parts"]<=4095,
         "CUSTODY_FINITE_CATALOG_DOMAIN")
    observations=bridge.get("source_observations")
    need(isinstance(observations,dict) and set(observations)==METADATA_OBSERVATIONS,
         "COMPLETE_CURRENT95_OBSERVATION_DOMAIN")
    expected=dict(files)
    expected.update({"receipts/"+n:p for n,p in receipts.items()})
    expected.update({"observations/"+n:p for n,p in observations.items()})
    need(len(expected)==34 and sum(pin(p)["bytes"] for p in expected.values())<=TOTAL_CAP,
         "COMPLETE_SELECTED_METADATA_BUDGET")
    selected=custody["selected_files"]
    need(isinstance(selected,dict) and set(selected)==set(expected),"EXACT_CATALOG_SELECTION_DOMAIN")
    paths=set()
    for name,value in selected.items():
        need(isinstance(value,dict) and set(value)=={"catalog_path","identity"}
             and value["identity"]==expected[name],"EXACT_CATALOG_SELECTED_PIN")
        path=safe_path(value["catalog_path"])
        need(path not in paths,"NO_DUPLICATE_CATALOG_SELECTION")
        paths.add(path)
        if name in files:
            need(path=="metadata/"+name,"EXACT_METADATA_OUTPUT_LOCATION")
        elif name=="receipts/registration-binding.json":
            need(path=="inputs/metadata-owner-binding.json","EXACT_REGISTRATION_LOCATION")
        elif name in {"receipts/append-terminal.json","receipts/append-report.json",
                      "receipts/append-candidate-plan.json"}:
            original={"receipts/append-terminal.json":"terminal.json",
                      "receipts/append-report.json":"append-report.json",
                      "receipts/append-candidate-plan.json":"candidate-plan.json"}[name]
            need(path=="append/"+original,"EXACT_PRIOR_APPEND_LOCATION")
        elif name in {"observations/execution.json","observations/candidate.json",
                      "observations/candidate-commit.raw"}:
            need(path==name[len("observations/"):],"EXACT_CURRENT_OBSERVATION_LOCATION")
        elif name=="observations/Root-controls.json":
            need(path=="inputs/Root-controls.json","EXACT_CURRENT_CONTROL_LOCATION")
        elif name.startswith("observations/") and name.endswith("-cases.json"):
            need(path==name[len("observations/"):],"EXACT_CURRENT_CASE_LOCATION")
        else:
            need(path.startswith("phases/") and len(path.split("/"))==2,
                 "EXACT_SELECTED_PHASE_DIRECTORY")
    return custody,expected

def metadata_commit_record(raw, expected, parent):
    need(isinstance(raw,bytes) and len(raw)<=1048576
         and hashlib.sha1(b"commit "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()==expected["commit"],
         "METADATA_RAW_COMMIT_IDENTITY")
    headers=raw.split(b"\n\n",1)[0].decode("utf-8",errors="strict").splitlines()
    need([x[5:] for x in headers if x.startswith("tree ")]==[expected["tree"]]
         and [x[7:] for x in headers if x.startswith("parent ")]==[parent],
         "METADATA_RAW_COMMIT_PARENT_TREE")
    return True


def metadata_transport_pin(value, maximum):
    need(isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"}
         and type(value["bytes"]) is int and 0<=value["bytes"]<=maximum
         and digest(value["sha256"],64) and digest(value["git_blob"],40),"TYPED_TRANSPORT_PIN")
    return value

def metadata_catalog(I, raw, custody, bridge):
    authenticate(raw,custody["catalog"],"complete current95 custody catalog")
    catalog=I.parsed(raw)
    need(isinstance(catalog,dict) and set(catalog)=={"schema","candidate","source","Root_DATA","files",
             "scope","canonical_gates","full_generation","native_acceptance","ref_before"}
         and catalog["schema"]=="p196.ledger-append.runtime.v1.Git-custody"
         and catalog["source"]==METADATA_PRODUCER["source"]
         and catalog["Root_DATA"]==METADATA_PRODUCER["original_DATA"]
         and catalog["candidate"]==custody["candidate"]
         and catalog["canonical_gates"]==bridge["canonical_gates"]
         and catalog["full_generation"] is None and catalog["native_acceptance"] is None
         and catalog["ref_before"] is None
         and catalog["scope"]=="Complete prepublication evidence; subsequent push receipt is in the run output.",
         "EXACT_CURRENT95_GZIP_CATALOG")
    rows=catalog["files"]
    need(isinstance(rows,list) and len(rows)==custody["catalog_files"]
         and 1<=len(rows)<=METADATA_TRANSPORT_LIMITS["catalog_files"],"WHOLE_CATALOG_FILE_DOMAIN")
    entries={"catalog.json":{"mode":"100644","git_blob":custody["catalog"]["git_blob"],
                              "bytes":custody["catalog"]["bytes"]}}
    by_path={};raw_total=compressed_total=parts=0
    for number,row in enumerate(rows):
        need(isinstance(row,dict) and set(row)=={"path","identity","compression","compressed_identity",
             "parts","whole_inverse_verified"} and row["compression"]=="gzip"
             and row["whole_inverse_verified"] is True,"TYPED_CATALOG_ROW")
        path=safe_path(row["path"])
        need(path not in by_path,"DUPLICATE_CATALOG_FILE")
        by_path[path]=row
        original=metadata_transport_pin(row["identity"],METADATA_TRANSPORT_LIMITS["catalog_file_bytes"])
        compressed=metadata_transport_pin(row["compressed_identity"],METADATA_TRANSPORT_LIMITS["catalog_file_bytes"])
        raw_total+=original["bytes"];compressed_total+=compressed["bytes"]
        need(raw_total<=METADATA_TRANSPORT_LIMITS["catalog_uncompressed_total"]
             and compressed_total<=METADATA_TRANSPORT_LIMITS["catalog_compressed_total"],
             "COMPLETE_CATALOG_AGGREGATE_CAP")
        domain=row["parts"]
        need(isinstance(domain,list) and 1<=len(domain)<=64 and compressed["bytes"]>=20,
             "FINITE_SINGLE_GZIP_PART_DOMAIN")
        offset=0
        for part_number,part in enumerate(domain):
            need(isinstance(part,dict) and set(part)=={"path","offset","identity"}
                 and part["path"]=="files/%04d/%04d.gzpart"%(number,part_number)
                 and type(part["offset"]) is int and part["offset"]==offset,
                 "EXACT_ORDINAL_GZIP_PART")
            value=metadata_transport_pin(part["identity"],METADATA_TRANSPORT_LIMITS["compressed_part_bytes"])
            need(value["bytes"]>0 and (part_number==len(domain)-1 or value["bytes"]==8388608)
                 and part["path"] not in entries,"COMPLETE_NONOVERLAPPING_GZIP_PART")
            entries[part["path"]]={"mode":"100644","git_blob":value["git_blob"],"bytes":value["bytes"]}
            offset+=value["bytes"];parts+=1
            need(parts<=METADATA_TRANSPORT_LIMITS["catalog_parts"],"COMPLETE_CATALOG_PART_CAP")
        need(offset==compressed["bytes"],"EXACT_WHOLE_COMPRESSED_LENGTH")
    need([r["path"] for r in rows]==sorted(by_path) and parts==custody["catalog_parts"],
         "COMPLETE_ORDERED_CATALOG_AND_PARTS")
    selected={};selected_raw=selected_compressed=0
    for name,binding in custody["selected_files"].items():
        path=binding["catalog_path"]
        need(path in by_path and by_path[path]["identity"]==binding["identity"],
             "SELECTED_CURRENT_RECORD_PRESENT")
        row=by_path[path]
        pin(row["identity"])
        selected_raw+=row["identity"]["bytes"];selected_compressed+=row["compressed_identity"]["bytes"]
        need(selected_raw<=TOTAL_CAP and selected_compressed<=TOTAL_CAP,"SELECTED_GZIP_AGGREGATE_CAP")
        selected[name]=row
    return catalog,entries,selected

def metadata_restoration_receipt(I, profile, profile_pin, binding_raw, adoption_raw, bridge,
                                 source, custody, selected_rows, raw):
    receipt=I.parsed(raw)
    need(isinstance(receipt,dict)
         and set(receipt)=={"schema","status","reader","profile","binding","Root_DATA_adoption",
             "custody","candidate","catalog","typed_tree","catalog_files","catalog_parts",
             "selected_gzip_members","complete_observations","runtime_observation",
             "original_requests","repository_mutated","git_objects_created","refs_changed","native_commands"},
         "COMPLETE_TYPED_RESTORATION_RECEIPT")
    need(receipt["schema"]=="p196.metadata-input.gzip-Git-restoration.v1"
         and receipt["status"]=="RESTORED_EXACT_CURRENT95_METADATA"
         and receipt["reader"]==profile["metadata_transport"]["reader"]
         and receipt["profile"]==profile_pin and receipt["binding"]==identity(binding_raw)
         and receipt["Root_DATA_adoption"]==identity(adoption_raw)
         and receipt["custody"]==custody["custody"] and receipt["candidate"]==custody["candidate"]
         and receipt["catalog"]==custody["catalog"] and receipt["typed_tree"]==custody["custody"]["tree"]
         and receipt["catalog_files"]==custody["catalog_files"]
         and receipt["catalog_parts"]==custody["catalog_parts"]
         and receipt["original_requests"]==0 and receipt["repository_mutated"] is False
         and receipt["git_objects_created"] is False and receipt["refs_changed"] is False
         and receipt["native_commands"]==0,"EXACT_RESTORATION_SOURCE_AND_BOUNDARIES")
    expected={name:{"catalog_path":row["path"],"identity":row["identity"],
        "compressed_identity":row["compressed_identity"],"parts":row["parts"],
        "whole_gzip_inverse":True,"gzip_CRC_verified":True} for name,row in selected_rows.items()}
    need(receipt["selected_gzip_members"]==expected,"COMPLETE_SELECTED_GZIP_PROOFS")
    observation=metadata_runtime_observations(I,source,bridge,custody,receipt["complete_observations"])
    need(receipt["runtime_observation"]==observation,"CURRENT95_ACTUAL_RUNTIME_JOIN")
    execution=I.parsed(receipt["complete_observations"]["execution.json"]["complete_utf8"].encode("utf-8"))
    for label,key,suffix in (("metadata","metadata_phase_record","exact-metadata-composition"),
                             ("append","same_job_prior_append","accepted-ledger-append")):
        phase=bridge[key] if label=="metadata" else bridge[key]["phase"]
        need(sum(p==phase["complete_record"] for p in execution["phases"])==1
             and phase["complete_record"]["label"].endswith("-"+suffix),
             "SAME_ACTUAL_JOB_METADATA_APPEND_PHASE")
        stem="phases/"+phase["complete_record"]["label"]+"."
        for name,extension in (("phase.json","result.json"),("stdout.txt","stdout"),("stderr.txt","stderr")):
            need(custody["selected_files"]["receipts/"+label+"-"+name]["catalog_path"]==stem+extension,
                 "EXACT_METADATA_APPEND_PHASE_LOCATION")
    return observation

def metadata_runtime_observations(I, source, bridge, transport, records):
    need(set(records)==METADATA_OBSERVATIONS,"METADATA_RUNTIME_OBSERVATION_SET")
    values={}
    for name,row in records.items():
        need(isinstance(row,dict) and set(row)=={"identity","complete_utf8"}
             and row["identity"]==bridge["source_observations"][name]
             and isinstance(row["complete_utf8"],str),"WHOLE_CURRENT_OBSERVATION:"+name)
        body=row["complete_utf8"].encode("utf-8")
        authenticate(body,row["identity"],"current95 observation "+name)
        values[name]=body
    execution=I.parsed(values["execution.json"]);controls=I.parsed(values["Root-controls.json"])
    candidate=I.parsed(values["candidate.json"]);job=bridge["same_job"]
    need(execution.get("schema")=="p196.ledger-append.runtime.v1.execution"
         and execution.get("controller_event",{}).get("run_id")==job["run_id"]
         and execution["controller_event"].get("attempt")==job["run_attempt"]
         and execution["controller_event"].get("controller")==job["activation_commit"]
         and execution.get("controls")==identity(values["Root-controls.json"])
         and execution.get("specification")==METADATA_PRODUCER["current_operative"]["runtime-spec.json"]
         and execution.get("fixed_source_target")==source["current"]["scope"]["A_target"]
         and execution.get("candidate")==candidate==transport["candidate"]
         and execution.get("native_commands")==0 and execution.get("original_artifact_requests")==0
         and execution.get("original_log_requests")==0 and execution.get("full_generation") is None
         and execution.get("final_context_acceptance") is None,"EXACT_CURRENT95_PREPUBLICATION_EXECUTION")
    need(controls.get("controller_source")==METADATA_PRODUCER["source"]
         and controls.get("root_source_review")==METADATA_PRODUCER["Root_source_adoption"]
         and controls.get("specification")==METADATA_PRODUCER["current_operative"]["runtime-spec.json"]
         and controls.get("bundle_files")==source["consumed_source"]["bundle_files"]
         and controls.get("input_DATA_adoption")==METADATA_PRODUCER["original_DATA"]
         and controls.get("metadata_selection")==METADATA_PRODUCER["selection"]
         and controls.get("metadata_target")==source["current"]["scope"]["metadata_target"],
         "EXACT_ACTUAL_CURRENT95_CONTROLS")
    metadata_commit_record(values["candidate-commit.raw"],candidate,
                           source["current"]["scope"]["metadata_target"]["commit"])
    spec_rows=[r for r in source["consumed_source"]["records"]
               if r["identity"]==METADATA_PRODUCER["current_operative"]["runtime-spec.json"]]
    need(len(spec_rows)==1,"ONE_WHOLE_CURRENT95_SPEC")
    spec=I.parsed(spec_rows[0]["raw"].encode("utf-8"))
    cases={};selected=transport["selected_files"]
    for name,count in (("append",22),("wrapper",30),("metadata",31)):
        result=I.parsed(values[name+"-cases.json"])
        expected=spec["metadata"]["cases"] if name=="metadata" else spec[name+"_cases"]
        methods=result.get("methods")
        need(result.get("schema")=="p196.ledger-append.runtime.v1.owned-cases"
             and result.get("suite")==name and type(result.get("count")) is int and result["count"]==count
             and result.get("complete") is True and result.get("successful") is True
             and all(type(result.get(k)) is int and result[k]==0 for k in ("failures","errors","skips","native_commands"))
             and isinstance(methods,list) and len(methods)==len(set(methods))==count
             and all(isinstance(x,str) for x in methods)
             and sorted(x.rsplit(".",1)[-1] for x in methods)==sorted(expected),
             "EXACT_CURRENT95_CASE_REPORT:"+name)
        phase=metadata_phase(I,values[name+"-phase.json"],values[name+"-stdout.txt"],
                             values[name+"-stderr.txt"],"-cases-"+name)
        label=phase["complete_record"]["label"]
        need(sum(p==phase["complete_record"] for p in execution["phases"])==1,
             "SAME_JOB_CASE_PHASE:"+name)
        for suffix,ext in (("phase","result.json"),("stdout","stdout"),("stderr","stderr")):
            key="observations/"+name+"-"+suffix+(".json" if suffix=="phase" else ".txt")
            need(selected[key]["catalog_path"]=="phases/"+label+"."+ext,
                 "EXACT_CASE_PHASE_PATH:"+name)
        cases[name]={"report":identity(values[name+"-cases.json"]),"phase":phase["identity"],"count":count}
    file_map={n:transport["selected_files"][n]["identity"] for n in METADATA_FILES}
    meta=execution.get("metadata_export",{})
    prior=execution.get("append_export",{})
    need(meta.get("actual_metadata_complete") is True
         and meta.get("complete_outputs")==file_map
         and meta.get("terminal")==file_map["terminal.json"]
         and meta.get("report")==file_map["metadata-report.json"]
         and meta.get("source_process")==bridge["metadata_phase_record"]["complete_record"],
         "CURRENT_EXECUTION_EXACT_EIGHT_METADATA_OUTPUTS")
    old=bridge["same_job_prior_append"]
    need(prior.get("actual_append_complete") is True
         and prior.get("complete_original_outputs")==old["files"]
         and prior.get("terminal")==old["terminal"] and prior.get("report")==old["report"]
         and prior.get("source_process")==old["phase"]["complete_record"],
         "CURRENT_EXECUTION_EXACT_PRIOR_APPEND_OUTPUTS")
    gates=execution.get("canonical_gates")
    need(gates==bridge.get("canonical_gates") and isinstance(gates,dict)
         and set(gates)=={"physical-migration","preservation"},"PRESERVED_CURRENT_GATE_OUTCOMES")
    for gate in gates.values():
        need(type(gate.get("exit_code")) is int
             and gate.get("status")==("PASS" if gate["exit_code"]==0 else "FAILED")
             and gate.get("scope")==candidate,"EXACT_CURRENT_GATE_OUTCOME")
    status=("EXACT_MAP_AND_CURRENT_TWO_GATES_PASS" if all(v["status"]=="PASS" for v in gates.values())
            else "EXACT_MAP_EXPORTED_CANONICAL_GATE_FAILURES_RETAINED")
    need(execution.get("status")==status,"PRESERVED_CURRENT_WRAPPER_OUTCOME")
    return {"same_job":job,"current95_source":METADATA_PRODUCER["source"],
            "Root_current95_source":METADATA_PRODUCER["Root_source_adoption"],
            "complete_source_cases":cases,"source_case_count":83,"postpublication_guard_cases":12,
            "guard_evidence_scope":"The separately genuine Root DATA authenticates the later 12 guard cases. The immutable prepublication catalog precedes that step; this reader does not relabel it as a catalog member.",
            "canonical_gates":gates,"native_acceptance_transferred":False}

def metadata_established_owners(I,E,L,C,R,after,accounting,selection):
    """Derive current owners from the completed six-stage inverse, without another registration."""
    text,document,locations,_,_=E.parse_manifest(after)
    migration=L.PhysicalMigration(Path("."),document)
    owners={}
    for number in (1,3):
        account=accounting["stages"][number];path=account["path"]
        rows=C.selected_rows(document,locations,text,migration,path)
        expected=account["owner_rows"]
        need(not rows["moves"] and not rows["edits"] and len(rows["new_files"])==len(expected)==1,
             "UNIQUE_ESTABLISHED_METADATA_OWNER")
        row=rows["new_files"][0];prior=expected[0]
        need(prior["collection"]=="new_files" and prior["operation"]=="replace"
             and row["pointer"]==["new_files",prior["index"]] and row["row"]==prior["after"]
             and migration.original_path(path)==path,"ESTABLISHED_OWNER_EXACT_AFTERIMAGE")
        owners[path]={"owner_category":"new_files","owner_established":True,"original_path":path,
            "source":selection["final_physical_target"],"input_ledger":identity(after),
            "pointer":row["pointer"],"row":row["row"],"raw_row_identity":identity(row["raw"]),
            "last_metadata_stage":account["stage"]}
    need(set(owners)=={R.SUBJECT,C.README},"EXACT_TWO_ESTABLISHED_METADATA_OWNERS")
    return {"schema":"p196.metadata-established-owner-continuation.v1",
        "status":"DERIVED_FROM_VERIFIED_CURRENT_METADATA_OUTPUT",
        "owners":owners,"original_owner_category":"undeclared","original_owner_established":False,
        "original_observation":selection["registration_original_observation"]["identity"],
        "Root_registration_admission":selection["selected_registration_admission"]["identity"],
        "new_registration_performed":False,"physical_delta":{"added":0,"modified":0,"deleted":0},
        "native_acceptance":None}

def metadata_export(I,E,L,C,R,P,profile,selection,tables,source,files,bodies,receipts,bridge):
    before,after = bodies["input.manifest.json"],bodies["composed.manifest.json"]
    report = I.parsed(bodies["metadata-report.json"])
    terminal = I.parsed(bodies["terminal.json"])
    plan = I.parsed(bodies["candidate-plan.json"])
    need(terminal.get("schema")=="p196.exact-metadata-owner.terminal.v1"
         and terminal.get("status")=="SUCCESS"
         and terminal.get("outputs")=={n:p for n,p in files.items() if n!="terminal.json"}
         and terminal.get("genuine_registration_authenticated") is True
         and terminal.get("original_owner_category")=="undeclared"
         and terminal.get("original_owner_established") is False
         and terminal.get("same_job_append_authenticated") is True
         and terminal.get("repository_mutated") is False
         and terminal.get("git_objects_created") is False and terminal.get("refs_changed") is False
         and terminal.get("native_commands")==0, "METADATA_COMPLETE_ORIGINAL_TERMINAL")
    need(report.get("schema")=="p196.exact-metadata-owner.report.v1"
         and report.get("status")=="EXACT_FOUR_METADATA_EXPORT_ONLY"
         and report.get("helper")==METADATA_PRODUCER["program"]
         and report.get("selection")==METADATA_PRODUCER["selection"]
         and report.get("source_base")==selection["append_source_target"]
         and report.get("source_target")==selection["final_physical_target"]==profile["source_base"]
         and report.get("before")==files["input.manifest.json"]
         and report.get("after")==files["composed.manifest.json"]
         and report.get("whole_manifest_inverse") is True
         and report.get("whole_body_pairs")==4 and report.get("metadata_stages")==4
         and report.get("unique_metadata_paths")==2 and report.get("owner_registration_stages")==1
         and report.get("registration_physical_delta")=={"added":0,"modified":0,"deleted":0}
         and report.get("historical_approval_records")==227
         and report.get("unchanged_preservation_receipt")==RECEIPT_PIN
         and report.get("repository_mutated") is False and report.get("git_objects_created") is False
         and report.get("refs_changed") is False and report.get("native_commands")==0
         and report.get("actual_candidate") is None and report.get("canonical_gate_result") is None
         and report.get("native_acceptance") is None, "METADATA_EXACT_ORIGINAL_REPORT")
    need(report.get("output_identities_before_report")==
         {n:p for n,p in files.items() if n not in {"metadata-report.json","terminal.json"}}
         and report.get("candidate_plan")==files["candidate-plan.json"], "METADATA_COMPLETE_REPORT_MAP")
    need(plan["operation"]["action"]=="M" and plan["operation"]["path"]==MANIFEST
         and plan["operation"]["mode"]=="100644"
         and plan["operation"]["after"]==files["composed.manifest.json"]
         and plan.get("native_acceptance") is None, "METADATA_EXACT_ORIGINAL_PLAN")
    verify_input_plan(I,plan,profile["source_base"],files["composed.manifest.json"])
    context = report.get("context")
    need(isinstance(context,dict)
         and context.get("selection")==METADATA_PRODUCER["selection"]
         and context.get("original_DATA")==selection["original_DATA"]
         and context.get("Root_A_intake_adoption")==selection["Root_A_intake_adoption"]["identity"]
         and context.get("Root_physical_adoptions")==[p["identity"] for p in selection["Root_physical_adoptions"]]
         and context.get("original_transition_tables")==[p["identity"] for p in selection["original_metadata_tables"]]
         and context.get("original_fourth_plan")==selection["original_fourth_plan"]["identity"]
         and context.get("native_acceptance") is None, "METADATA_EXACT_ADOPTION_PROVENANCE")
    owner = metadata_registration(I,C,R,P,selection,receipts)
    need(context.get("owner_registration")==owner
         and bridge.get("registration")==owner
         and bridge.get("physical_adoptions")==context["Root_physical_adoptions"],
         "METADATA_REGISTRATION_AND_PHYSICAL_DATA_JOINS")
    prior = metadata_prior_append(I,profile,selection,report,files,receipts)
    need(bridge.get("same_job_prior_append")==prior, "METADATA_GENUINE_PRIOR_APPEND_JOIN")
    phase = metadata_phase(I,receipts["metadata-phase.json"],receipts["metadata-stdout.txt"],
                           receipts["metadata-stderr.txt"],"-exact-metadata-composition")
    need(bridge.get("metadata_phase_record")==phase, "METADATA_GENUINE_CURRENT_PHASE_JOIN")
    need(I.parsed(receipts["metadata-stdout.txt"])==
         {"status":"EXACT_FOUR_METADATA_EXPORT_ONLY","manifest_after":files["composed.manifest.json"],
          "candidate_tree":plan["tree"],"current_native":None}, "METADATA_ACTUAL_STDOUT")
    lines = bodies["source-pairs.jsonl"].splitlines()
    need(len(lines)==4 and all(lines), "METADATA_JSONL_PAIR_DOMAIN")
    pairs = [I.parsed(line) for line in lines]
    result = metadata_owner_stages(I,E,L,C,R,selection,tables,before,after,
        I.parsed(bodies["metadata.patches.json"]),I.parsed(bodies["owner-accounting.json"]),pairs,report)
    result["established_owner_continuation"]=metadata_established_owners(
        I,E,L,C,R,after,I.parsed(bodies["owner-accounting.json"]),selection)
    result.update({"source_plan":files["candidate-plan.json"],"input_candidate_tree":plan["tree"],
                   "metadata_phase":phase["identity"],"prior_append_phase":prior["phase"]["identity"],
                   "same_job":bridge["same_job"],"registration_evidence":owner,
                   "prior_append_evidence_reuse":
                   "The literal producer and genuine Root DATA bind all eight prior A outputs and their whole inverse. This admission rereads the whole prior terminal, report, plan and actual streams; it does not claim another read of the old 83 MB source ledger."})
    return result

def metadata_input_custody(I,E,L,folder,root,profile,profile_pin,binding_raw,adoption_raw):
    need(root is not None and root.is_dir() and not root.is_symlink(),
         "METADATA_SELECTED_SOURCE_ROOT")
    budget = {"bytes":0,"files":0}
    selection,source = metadata_source(I,root,profile,budget)
    files,receipt_pins,adoption,bridge = metadata_data_scope(
        I,profile,profile_pin,binding_raw,adoption_raw,source)
    custody,expected=metadata_transport_selection(profile,profile_pin,binding_raw,adoption_raw,files,receipt_pins,bridge)
    need(folder.is_dir() and not folder.is_symlink()
         and {p.name for p in folder.iterdir()}==METADATA_FILES|{"receipts","transport.json","transport-catalog.json"},
         "METADATA_EXACT_EIGHT_AND_RECEIPTS")
    receipt_folder = folder/"receipts"
    need(receipt_folder.is_dir() and not receipt_folder.is_symlink()
         and {p.name for p in receipt_folder.iterdir()}==METADATA_RECEIPTS,
         "METADATA_EXACT_RECEIPT_DIRECTORY")
    catalog_raw=metadata_read(folder,"transport-catalog.json",custody["catalog"],budget,16777216)
    catalog,typed_entries,selected_rows=metadata_catalog(I,catalog_raw,custody,bridge)
    need(I.hierarchy_hash(typed_entries)==custody["custody"]["tree"],"CATALOG_COMPLETE_TYPED_TREE")
    transport_raw=read_file(folder/"transport.json",METADATA_TRANSPORT_LIMITS["receipt_bytes"])
    budget["bytes"]+=len(transport_raw);budget["files"]+=1
    need(budget["bytes"]<=TOTAL_CAP and budget["files"]<=32,"METADATA_COMPLETE_INPUT_BUDGET")
    observation=metadata_restoration_receipt(I,profile,profile_pin,binding_raw,adoption_raw,bridge,
                                             source,custody,selected_rows,transport_raw)
    C,R,P = metadata_libraries(root,budget)
    tables = C.selected_transitions(metadata_api(),I,selection)
    bodies = {name:metadata_read(folder,name,files[name],budget) for name in sorted(METADATA_FILES)}
    receipts = {name:metadata_read(receipt_folder,name,receipt_pins[name],budget,
                67108864 if name.endswith(".txt") else 4194304) for name in sorted(METADATA_RECEIPTS)}
    result = metadata_export(I,E,L,C,R,P,profile,selection,tables,source,files,bodies,receipts,bridge)
    need(result["input_candidate_tree"]==custody["candidate"]["tree"],
         "ACTUAL_CANDIDATE_AND_COMPLETE_SOURCE_PLAN")
    result["current95_runtime"]=observation
    result["typed_gzip_restoration"]=identity(transport_raw)
    result["typed_gzip_catalog"]=custody["catalog"]
    return bodies["composed.manifest.json"],{
        "binding":identity(binding_raw),"Root_DATA_adoption":identity(adoption_raw),
        "input_kind":"metadata-owner-composition","input_map":files["composed.manifest.json"],
        "complete_input_files":files,"source_target":profile["source_base"],
        "input_whole_inverse":True,"input_candidate_tree":result["input_candidate_tree"],
        "metadata_custody":result,"original_gate_or_native_credit_transferred":False}

def append_document(I, E, L, repo, original, baseline, base, target, profile, table, context, physical):
    text, doc, locations, arrays, close = E.parse_manifest(original)
    key = profile["continuation_key"]
    need(doc["schema_version"] == 1 and doc["base_commit"] == BASELINE
         and isinstance(doc.get(PRESERVED_KEY),dict) and key not in doc, "APPEND_BASE_OR_REPEATED_KEY")
    migration = L.PhysicalMigration(repo,doc)
    E.logical_current_check(migration,logical_tree(baseline),logical_tree(base))
    exact_additions(base,target,table["new_files"])
    baseline_destinations = {migration.resolve(p) for p in baseline}
    for row in table["new_files"]:
        path = row["path"]
        need(path not in baseline and path not in baseline_destinations
             and path not in migration.moves and path not in migration._old_for_new
             and path not in migration.edits and path not in migration.new_files,
             "NEW_LEDGER_OWNER_COLLISION")
    continuation = {"schema":"p196.ledger-append.accepted-table-continuation.v1",
        "status":"EXACT_SOURCE_EXPORT_CURRENT_GATES_PENDING",
        "input_map":identity(original),"table":profile["table"],
        "source_base":profile["source_base"],"source_target":profile["source_target"],
        "stages":table["stages"],"counts":table["counts"],
        "input_custody":context,"physical_adoptions":physical,
        "source_contract":profile["source_contract"],
        "baseline_commit":BASELINE,"whole_inverse_rule":"Delete the two recorded insertions; literal physical_migration.restore_edits.",
        "all_previous_bytes_and_227_approvals_literal":True,
        "opaque_body_qualification":"Git blob/mode/size only unless the selected table supplies a SHA256.",
        "native_acceptance":None,"canonical_gate_result":None}
    spans = E.array_splices(text,"new_files",locations["new_files"],arrays["new_files"],
                            {},set(),table["new_files"])
    need(len(spans) == 1, "ONE_ARRAY_APPEND")
    start, end, body, role = spans[0]
    need(not text[start:end].strip() and body.endswith("\n  "), "ONLY_ARRAY_WHITESPACE_TAIL")
    # Reuse the exact reviewed serializer while retaining every old whitespace byte.
    insertion = (start,start,body[:-3],role)
    top = ",\n  " + json.dumps(key) + ": " + \
          json.dumps(continuation,ensure_ascii=False,indent=2,allow_nan=False).replace("\n","\n  ") + "\n"
    patches = E.byte_patches(original,text,[insertion,(close,close,top,"top-level/"+key)])
    need(len(patches) == 2 and all(h["old"] == "" for h in patches), "ONLY_TWO_INSERTIONS")
    after = E.forward(original,patches)
    need(len(after) <= FILE_CAP and L.restore_edits(after,patches) == original, "WHOLE_APPEND_INVERSE")
    newer = I.parsed(after)
    need(set(newer) == set(doc) | {key}, "TOP_LEVEL_KEY_DOMAIN")
    for name, value in doc.items():
        if name != "new_files":
            need(newer[name] == value, "OLD_TOP_LEVEL_LITERAL")
    need(newer["new_files"] == doc["new_files"] + table["new_files"], "EXACT_ROW_APPEND_AND_ORDER")
    E.logical_current_check(L.PhysicalMigration(repo,newer),logical_tree(baseline),logical_tree(target))
    accounting = {"schema":"p196.ledger-append.row-accounting.v1","table":profile["table"],
        "source_base":profile["source_base"],"source_target":profile["source_target"],
        "previous_rows":{n:len(doc[n]) for n in ("moves","edits","new_files")},
        "current_rows":{n:len(newer[n]) for n in ("moves","edits","new_files")},
        "added_rows":table["new_files"],"unmodified_previous_rows":True,
        "whole_old_bytes_retained":True,"continuation_key":key}
    return after, patches, accounting

def candidate_plan(I, E, repo, selected, target, after_pin):
    original = E.git_read(repo,["cat-file","blob",target[MANIFEST]["git_blob"]],FILE_CAP)
    old_pin = identity(original)
    need(old_pin["git_blob"] == target[MANIFEST]["git_blob"]
         and old_pin["bytes"] == target[MANIFEST]["bytes"]
         and target[MANIFEST]["mode"] == "100644", "TARGET_ORIGINAL_LEDGER")
    child, directories = after_pin["git_blob"], []
    for directory, name in (("docs/history","physical_migration.json"),("docs","history"),("","docs")):
        ref = selected["commit"] + (":" + directory if directory else "")
        rows = I.tree_rows(E.git_read(repo,["ls-tree","-z",ref],TREE_CAP))
        before_tree = E.git_read(repo,["rev-parse",ref if directory else selected["commit"]+"^{tree}"],128).strip().decode("ascii")
        need(I.tree_hash(rows) == before_tree
             and sum(r["path"] == name for r in rows) == 1, "TARGET_DIRECTORY_EXACT")
        if directory == "docs/history":
            need(next(r for r in rows if r["path"] == name)["sha"] == old_pin["git_blob"], "TARGET_LEDGER_CHILD")
        newer = [dict(r,sha=child) if r["path"] == name else dict(r) for r in rows]
        child = I.tree_hash(newer)
        directories.append({"directory":directory,"changed_name":name,"before_tree":before_tree,
                            "after_tree":child,"before":rows,"after":newer})
    need(directories[-1]["before_tree"] == selected["tree"], "TARGET_ROOT")
    expected = dict(target)
    expected[MANIFEST] = {"mode":"100644","git_blob":after_pin["git_blob"],"bytes":after_pin["bytes"]}
    need(I.hierarchy_hash(expected) == child, "COMPLETE_PLANNED_TREE")
    return {"schema":"p196.ledger-append.candidate-plan.v1","base_commit":selected["commit"],
        "base_tree":selected["tree"],"ordered_parents":[selected["commit"]],
        "tree":child,"directories":directories,"operation":{"action":"M","path":MANIFEST,
        "mode":"100644","before":old_pin,"after":after_pin},"actual_commit":None,
        "actual_tree_created":False,"authority":None,"native_acceptance":None,
        "canonical_gate_result":None}

def emit(I, out, name, data):
    need(name in ALLOWED and name not in STATE["outputs"] and len(STATE["outputs"]) < 9, "OUTPUT_DOMAIN")
    need(len(data) <= FILE_CAP and sum(x["bytes"] for x in STATE["outputs"].values()) + len(data) <= TOTAL_CAP,
         "OUTPUT_BYTES")
    path = out/name
    with path.open("xb") as f:
        need(f.write(data) == len(data), "SHORT_OUTPUT")
        f.flush()
        os.fsync(f.fileno())
    expected = identity(data)
    need(identity(read_file(path)) == expected, "OUTPUT_READBACK")
    STATE["outputs"][name] = expected
    return expected

def run(args):
    sys.dont_write_bytecode = True
    root = Path(args.inputs).resolve(strict=True)
    I, E, L = load_libraries(root)
    I.install_limits()
    repo = Path(args.repo).resolve(strict=True)
    out = Path(args.out)
    need(repo.is_dir() and out.parent.resolve(strict=True).is_dir()
         and not out.exists() and not out.is_symlink()
         and not out.resolve().is_relative_to(repo), "FRESH_EXTERNAL_OUTPUT")
    out.mkdir(mode=0o700); STATE["out"] = str(out)
    self_pin = identity(read_file(Path(__file__)))
    profile_raw, binding_raw = read_file(args.profile,1048576), read_file(args.binding,1048576)
    need(digest(args.profile_sha256,64) and hashlib.sha256(profile_raw).hexdigest() == args.profile_sha256,
         "SELECTED_PROFILE_WHOLE_SHA")
    need(digest(args.binding_sha256,64) and hashlib.sha256(binding_raw).hexdigest() == args.binding_sha256,
         "SELECTED_BINDING_WHOLE_SHA")
    profile, profile_pin = I.parsed(profile_raw), identity(profile_raw)
    table = selected_table(I,profile,read_file(args.table,32*1024*1024))
    need(profile["literal_inputs"]["helper"] == LIBRARIES["integrate_post14d.py"]
         and profile["literal_inputs"]["exporter"] == LIBRARIES["repair_physical_ledger.py"]
         and profile["literal_inputs"]["loader"] == LIBRARIES["physical_migration.py"]
         and profile["literal_inputs"]["spec"] == SPEC_PIN
         and profile["literal_inputs"]["preservation_receipt"] == RECEIPT_PIN
         and profile["literal_inputs"]["preservation_audit"] == AUDIT_PIN, "LITERAL_PREDECESSOR_PROGRAMS")
    contract_raw = read_file(root/"source-contract.json",1048576)
    authenticate(contract_raw,profile["source_contract"],"literal append contract")
    need(I.parsed(contract_raw)["current_bounds"] == LIMITS, "LITERAL_CONTRACT_BOUNDS")
    physical = physical_adoptions(I,root,profile)
    producer = input_producer_adoption(I,root,profile)
    STATE["stage"] = "authenticate-successful-input"
    before, context = input_custody(I,E,L,Path(args.data).resolve(strict=True),profile,profile_pin,
                                   binding_raw,read_file(args.input_adoption,4*1024*1024),self_pin,root)
    context["input_producer_source_adoption"] = producer
    STATE["genuine_input_authenticated"] = True
    STATE["stage"] = "complete-fixed-trees"
    need(E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii") ==
         profile["source_target"]["commit"], "FIXED_TARGET_CHECKOUT")
    need(not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"]), "DIRTY_CHECKOUT")
    baseline = size_tree(I,E,repo,profile["baseline"])
    base = size_tree(I,E,repo,profile["source_base"])
    def read_blob(sha, length):
        need(digest(sha,40) and type(length) is int and 0 <= length <= FILE_CAP, "BLOB_BOUND")
        raw = E.git_read(repo,["cat-file","blob",sha],length)
        need(len(raw) == length and identity(raw)["git_blob"] == sha, "GIT_OBJECT_BYTES")
        return raw
    input_future = dict(base)
    input_future[MANIFEST] = {"mode":"100644","git_blob":identity(before)["git_blob"],"bytes":len(before)}
    need(I.hierarchy_hash(input_future) == context["input_candidate_tree"], "WHOLE_INPUT_PLANNED_TREE")
    target, proofs, aliases = verify_stages(I,E,repo,profile,table,base,read_blob)
    for path, expected in ((PRESERVATION,RECEIPT_PIN),("tools/physical_migration.py",LIBRARIES["physical_migration.py"]),
                           ("tools/audit_preservation.py",AUDIT_PIN)):
        tuple_expected = {"mode":"100644","git_blob":expected["git_blob"],"bytes":expected["bytes"]}
        need(base.get(path) == tuple_expected and target.get(path) == tuple_expected, "LITERAL_ACTIVE_SUPPORT")
        authenticate(read_file(E.repository_file(repo,path)),expected,path)
    need(len(I.parsed(read_file(E.repository_file(repo,PRESERVATION)))["changes"]) == 227,
         "EXACT_227_APPROVAL_RECORDS")
    STATE["stage"] = "insertion-only-ledger-append"
    after, patches, accounting = append_document(I,E,L,repo,before,baseline,base,target,
                                                 profile,table,context,physical)
    emit(I,out,"input.manifest.json",before)
    after_pin = emit(I,out,"appended.manifest.json",after)
    emit(I,out,"append.patches.json",I.encoded({"schema":"p196.ledger-append.whole-correspondence.v1",
         "before":identity(before),"after":after_pin,"coordinate_unit":"original UTF-8 bytes",
         "forward":patches,"whole_inverse":True,"all_other_bytes_literal":True,
         "profile":profile_pin,"table":profile["table"]}))
    emit(I,out,"row-accounting.json",I.encoded(accounting))
    emit(I,out,"tree-proof.json",I.encoded({"schema":"p196.ledger-append.complete-tree-proof.v1",
         "baseline":profile["baseline"],"source_base":profile["source_base"],
         "source_target":profile["source_target"],"stages":proofs,"aliases":aliases,
         "all_before_and_after_leaf_domains_checked":True,"whole_trees_rehashed":True,
         "actual_target_files":len(target),"native_acceptance":None}))
    plan = candidate_plan(I,E,repo,profile["source_target"],target,after_pin)
    plan_pin = emit(I,out,"candidate-plan.json",I.encoded(plan))
    authenticate(read_file(E.repository_file(repo,PRESERVATION)),RECEIPT_PIN,"final whole227 receipt")
    need(not E.git_read(repo,["status","--porcelain=v1","-z","--untracked-files=normal"]), "CHECKOUT_CHANGED")
    need(E.git_read(repo,["rev-parse","--verify","HEAD"],128).strip().decode("ascii") ==
         profile["source_target"]["commit"], "HEAD_CHANGED")
    report = {"schema":"p196.ledger-append.report.v1","status":"EXACT_APPEND_EXPORT_ONLY",
        "helper":self_pin,"profile":profile_pin,"table":profile["table"],"source_base":profile["source_base"],
        "source_target":profile["source_target"],"input_custody":context,"physical_adoptions":physical,
        "before":identity(before),"after":after_pin,"whole_manifest_inverse":True,
        "whole_old_bytes_preserved":True,"historical_approval_records":227,
        "unchanged_preservation_receipt":RECEIPT_PIN,"append_counts":table["counts"],
        "continuation_key":profile["continuation_key"],"candidate_plan":plan_pin,
        "output_identities_before_report":dict(STATE["outputs"]),"repository_mutated":False,
        "git_objects_created":False,"refs_changed":False,"native_commands":0,"actual_candidate":None,
        "current_Python_tests":None,"physical_migration_validate":None,"audit_preservation":None,
        "canonical_generation":None,"native_acceptance":None}
    emit(I,out,"append-report.json",I.encoded(report))
    STATE["stage"] = "complete"
    emit(I,out,"terminal.json",I.encoded({"schema":"p196.ledger-append.terminal.v1","status":"SUCCESS",
         "outputs":dict(STATE["outputs"]),"genuine_input_authenticated":True,
         "execution_scope":"read-only exact ledger append preparation","native_commands":0,"refs_changed":False}))
    print(json.dumps({"status":report["status"],"manifest_after":after_pin,"candidate_tree":plan["tree"],
                      "current_native":None},sort_keys=True))
    return 0

def main():
    parser = argparse.ArgumentParser()
    for name in ("repo","inputs","table","profile","profile-sha256","binding","binding-sha256",
                 "data","input-adoption","out"):
        parser.add_argument("--"+name,required=True)
    args = parser.parse_args()
    try:
        return run(args)
    except BaseException as exc:
        signal.setitimer(signal.ITIMER_REAL,0)
        failure = {"schema":"p196.ledger-append.failure.v1","status":"FAILED",
            "stage":STATE["stage"],"exception_type":type(exc).__name__,
            "message":str(exc)[:1024],"outputs_completed":dict(STATE["outputs"]),
            "genuine_input_authenticated":STATE["genuine_input_authenticated"],
            "repository_mutated":False,"git_objects_created":False,"refs_changed":False,
            "native_commands":0,"current_acceptance":None}
        if "out" in STATE:
            try:
                class JSON:
                    @staticmethod
                    def encoded(value):
                        return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode("utf-8")
                emit(JSON,Path(STATE["out"]),"failure.json",JSON.encoded(failure))
            except BaseException:
                pass
        print(json.dumps(failure,sort_keys=True))
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)

if __name__ == "__main__":
    raise SystemExit(main())
