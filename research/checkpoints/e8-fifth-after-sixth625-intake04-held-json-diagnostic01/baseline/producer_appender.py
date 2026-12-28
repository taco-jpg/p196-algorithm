#!/usr/bin/env python3
"""Fixed Fifth03 append to actual Sixth625; original Carry624 proof context is unchanged.

The single output parent is exact Sixth625. The second complete evidence tree is
validation of the admitted Fifth native result in its original Carry624 context.
Both validators are unchanged279f; all625 parent records and full original trees
are preserved. No compiler, checker, proof replay, synthetic master, or native
edge above625 is created. Future native consumers use recovered() on this exact
composition; an ordinary historical native-intake dispatcher is not substituted.
"""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, json, os, re, resource, shutil, signal, stat, sys, traceback
sys.dont_write_bytecode = True
SELF_PATH = "research/ci/e8_prefix_certificate_recovery/intake_fifth_after_sixth625_v1.py"
INTAKE_STATUS = "EXACT_FIFTH_ON_SIXTH626_FIXED_APPEND_RESTORED_NO_PROOF_EXECUTION"
RECEIPT_SCHEMA = "e8-fixed-fifth-on-sixth626-receipt-v1"
MAX_CHAIN_DEPTH = 64
PRIOR_FILENAME = "intake_after_scalar_moving622_279f_history.py"
PRIOR_BINDING = {
  "git_blob": "279f66538bac846a5d49278ae81989fc8f0a1c80",
  "sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8",
  "bytes": 95776
}
HISTORY_BINDINGS = {
  "intake_after_scalar_moving622_c6b42d5_history.py": {
    "git_blob": "c6b42d5dfd25c7e5918db7cbe5920ff422b264eb",
    "sha256": "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858",
    "bytes": 90387
  },
  "intake_after_scalar_moving622_c458_history.py": {
    "git_blob": "c45838dcea434ff52728e78acfd5a5039999550d",
    "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",
    "bytes": 78898
  }
}
PROFILE_BINDING = {
  "path": "research/ci/e8_prefix_certificate_recovery/fifth_on_sixth626_profile_v1.json",
  "sha256": "374e5570d74b69d32c3ff9d7776c93d3ed8f742111e40736d666378792c1ed28",
  "bytes": 21439
}
PLAN_FIXED = {
  "schema": "e8-fixed-fifth-on-sixth626-intake-plan-v1",
  "status": "EXACT_ACCEPTED_INPUTS_BOUND_PENDING_APPEND",
  "execution_mode": "metadata_only",
  "intake_path": "research/ci/e8_prefix_certificate_recovery/intake_fifth_after_sixth625_v1.py",
  "utility_path": "research/ci/d13_spatial4_periodfree/gate.py",
  "utility_sha256": "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9",
  "legacy_intake_path": "research/ci/e8_prefix_certificate_recovery/intake127.py",
  "legacy_intake_sha256": "b14881ea74706348060100944cd7b7d4deef5258837c20432b1ade0a6874ae95",
  "runtime": {
    "lean_release": "leanprover/lean4:v4.19.0",
    "compiler_sha256": "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
    "checker_sha256": "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
    "checker_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
    "checker_repository": "https://github.com/leanprover/lean4checker"
  },
  "limits": {
    "cpu_affinity_count": 1,
    "threads": 1,
    "address_space_bytes": 8589934592,
    "proof_action_cpu_seconds": 1200,
    "proof_action_wall_seconds": 1210,
    "native_attempt_is_fresh": True
  },
  "storage": {
    "mode": "FULL_CHAINS_IMMUTABLE_HARDLINK_OR_EXACT_COPY",
    "maximum_copy_bytes": 25598848712,
    "minimum_free_after_bytes": 268435456
  },
  "common_parent": {
    "pairs": 625,
    "source_plan_sha256": "e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc",
    "intake_receipt_sha256": "288f8466f079aab4f812508a0804dec2bfac6c77c40d80a699c38e7ebfc769ff",
    "modules_sha256": "82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f"
  },
  "cohorts": [
    {
      "id": "fifth",
      "validation_plan": {
        "git_blob": "e36fae5037bd300e729b28a4b8d1f7f59aa27459",
        "sha256": "4c4fc753cf96e7d661740c9fd9235725a47ef2d29f248a260c7009bca9a1c350",
        "bytes": 3704
      },
      "original_native_input": {
        "pairs": 624,
        "source_plan_sha256": "17a50f90bc7066398aee6a5919c0117e07ce1c0e48a2d14861b59791ae6d9bff",
        "intake_receipt_sha256": "d8b8f146574637721f2249aa6f7a0428226a1cef56327881d6526c6aba8c0348",
        "modules_sha256": "798c4f16c5d4ec6457413d7e0146dd2dc5c8ab243c1dab2bb1905f08f3d3b713"
      },
      "target_order": [
        "P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound"
      ]
    }
  ],
  "composition_profile": {
    "path": "research/ci/e8_prefix_certificate_recovery/fifth_on_sixth626_profile_v1.json",
    "sha256": "374e5570d74b69d32c3ff9d7776c93d3ed8f742111e40736d666378792c1ed28",
    "bytes": 21439
  },
  "required_evidence": {
    "path": "research/ci/e8_fifth_after_sixth625_intake01_v1/references/required104.json",
    "sha256": "b248ed0c1da6175b8af6328cad7e2936d32e7c2bf4f7ba880bba46348c280ecf",
    "bytes": 157792
  },
  "fifth_acceptance": {
    "path": "research/ci/e8_fifth_after_sixth625_intake01_v1/references/accepted_fifth.json",
    "sha256": "c79319a4fc278a6fb5d22247268d583d9c23562cfdb9cf9fae0e910537b84bc3",
    "bytes": 9965
  },
  "parent_acceptance": {
    "path": "research/ci/e8_fifth_after_sixth625_intake01_v1/references/accepted_sixth625.json",
    "sha256": "8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06",
    "bytes": 11741
  },
  "validation_plan": {
    "path": "research/ci/e8_fifth_after_sixth625_intake01_v1/FIFTH_ORIGINAL_CONTEXT_PLAN.json",
    "sha256": "4c4fc753cf96e7d661740c9fd9235725a47ef2d29f248a260c7009bca9a1c350",
    "bytes": 3704
  }
}
REFERENCE_NAMES = {
  "composition_profile": "composition_profile.json",
  "required_evidence": "required104.json",
  "fifth_acceptance": "accepted_fifth.json",
  "parent_acceptance": "accepted_sixth625.json",
  "validation_plan": "FIFTH_ORIGINAL_CONTEXT_PLAN.json"
}
OUTPUT_JSON = {"modules": "modules.json", "membership": "membership.json", "cohorts": "original_cohorts.json", "scope": "scope.json"}
ORIGINAL_ROOT_NAMES = {"source_pins.json", "intake_receipt.json", "modules.json", "outer_files.json", "payload", "proof_basis", "parent_intake", "native_source", "original"}

def need(value, message):
    if not value:
        raise ValueError(message)

def runtime_guard():
    if not __debug__ or sys.flags.optimize:
        raise RuntimeError("Python optimization is forbidden; original validators use assertions.")

def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result

def reject_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)

def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object, parse_constant=reject_constant)

def read_json(path):
    return parse(Path(path).read_bytes())

def relative(name):
    need(isinstance(name, str) and name and "\\" not in name and not any(ord(c) < 32 for c in name),
         "Invalid relative path")
    p = PurePosixPath(name)
    need(not p.is_absolute() and all(x not in ("", ".", "..") for x in name.split("/")),
         "Unsafe relative path")
    need(p.as_posix() == name, "Noncanonical relative path")
    return p

def file_at(root, name):
    return Path(root).joinpath(*relative(name).parts)

def imports(path):
    return re.findall(r"^\s*import\s+([A-Za-z0-9_.]+)\s*$", Path(path).read_text(), re.M)

def canonical_root(path):
    p = Path(os.path.abspath(path))
    need(p.resolve(strict=True) == p, "Symlink or noncanonical root")
    need(stat.S_ISDIR(p.lstat().st_mode), "Expected directory")
    return p

def digest_string(value, length=64):
    need(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(length) + r"}", value),
         "Malformed digest")
    return value

def natural(value, positive=False):
    need(type(value) is int and value >= (1 if positive else 0), "Invalid natural number")
    return value

def descriptor(value):
    need(isinstance(value, dict) and set(value) == {"path", "sha256", "bytes"},
         "Exact file descriptor required")
    relative(value["path"])
    digest_string(value["sha256"])
    natural(value["bytes"], True)
    return value

def checked_file(path, digest, size=None):
    path = Path(path)
    need(path.resolve(strict=True) == path.absolute(), "Symlink in file path")
    need(stat.S_ISREG(path.lstat().st_mode), "Nonregular file")
    if size is not None:
        need(path.stat().st_size == size, "File size mismatch: " + str(path))
    need(sha(path) == digest, "File hash mismatch: " + str(path))
    return path

def tree_snapshot(root, original=False):
    """Inventory complete regular-file trees; never follow links or omit ancestry."""
    root = canonical_root(root)
    if original:
        names = {x.name for x in root.iterdir()}
        need(names <= ORIGINAL_ROOT_NAMES and ORIGINAL_ROOT_NAMES - {"original"} <= names,
             "Unexpected original intake root membership")
    files, directories = {}, {"": stat.S_IMODE(root.lstat().st_mode)}
    for current, dirs, names in os.walk(root, followlinks=False):
        current = Path(current)
        for name in sorted(dirs):
            path = current / name
            mode = path.lstat().st_mode
            need(stat.S_ISDIR(mode) and not path.is_symlink(), "Symlink/special directory")
            rel = path.relative_to(root).as_posix(); relative(rel)
            directories[rel] = stat.S_IMODE(mode)
        for name in sorted(names):
            path = current / name
            before = path.lstat()
            need(stat.S_ISREG(before.st_mode) and not path.is_symlink(), "Symlink/special file")
            rel = path.relative_to(root).as_posix(); relative(rel)
            digest = sha(path)
            after = path.lstat()
            need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_mode) ==
                 (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_mode),
                 "Source changed during inventory")
            files[rel] = {"bytes": before.st_size, "sha256": digest, "mode": stat.S_IMODE(before.st_mode)}
    return {"files": dict(sorted(files.items())), "directories": dict(sorted(directories.items()))}

def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")

def fsync_directory(path):
    fd = os.open(path, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

def write_json(path, value, replace=False):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    need(not os.path.lexists(path) or replace, "Refuse to overwrite output")
    if os.path.lexists(path):
        need(path.is_file() and not path.is_symlink() and path.stat().st_nlink == 1,
             "Receipt replacement must not affect any linked original")
    temporary = path.with_name(path.name + ".tmp")
    with temporary.open("xb") as stream:
        stream.write(encoded(value)); stream.flush(); os.fsync(stream.fileno())
    os.replace(temporary, path)
    fsync_directory(path.parent)

def saved_roots(directory, plan):
    roots = {"parent": Path(directory) / "provenance/common_parent"}
    roots.update({c["id"]: Path(directory) / "provenance/cohorts" / c["id"] for c in plan["cohorts"]})
    return roots

def immutable_link_possible(path, binding, device):
    current = Path(path).lstat()
    need(stat.S_ISREG(current.st_mode) and not Path(path).is_symlink(), "Regular source required")
    need(stat.S_IMODE(current.st_mode) == binding["mode"] and current.st_size == binding["bytes"],
         "Source mode or size changed")
    need(not (binding["mode"] & 0o7000), "Special permission bits forbidden")
    return current.st_dev == device and not (binding["mode"] & 0o222)

def storage_preflight(out, roots, snapshots, result, plan, reference_paths, pins):
    """A bounded full-tree plan; no copy-first/dedup-later assumption."""
    out = Path(out)
    out_parent = canonical_root(out.parent)
    destinations = saved_roots(out, plan)
    device = out_parent.stat().st_dev
    fs = os.statvfs(out_parent)
    block = max(4096, fs.f_frsize)
    actions, copy_bytes, copy_allocation, link_count, directory_count, journal_bytes = 0, 0, 0, 0, 0, 0
    def journal_bound(source, target, binding, link):
        row = {"source": str(source), "target": str(target),
               "method": "FRESH_IMMUTABLE_HARDLINK" if link else "FRESH_EXACT_COPY", **binding}
        return len((json.dumps(row, sort_keys=True) + "\n").encode("utf-8"))
    for key, root in roots.items():
        directory_count += len(snapshots[key]["directories"])
        for name, binding in snapshots[key]["files"].items():
            actions += 1
            link = immutable_link_possible(file_at(root, name), binding, device)
            journal_bytes += journal_bound(file_at(root, name), file_at(destinations[key], name), binding, link)
            if link:
                link_count += 1
            else:
                copy_bytes += binding["bytes"]
                copy_allocation += ((binding["bytes"] + block - 1) // block) * block
    payload_directories = set()
    for name, (owner, binding) in result["owners"].items():
        for key in ("source", "object"):
            rel = "payload/" + binding[key]
            identity = snapshots[owner]["files"][rel]
            actions += 1
            link = immutable_link_possible(file_at(roots[owner], rel), identity, device)
            journal_bytes += journal_bound(file_at(roots[owner], rel), file_at(out, rel), identity, link)
            if link:
                link_count += 1
            else:
                copy_bytes += identity["bytes"]
                copy_allocation += ((identity["bytes"] + block - 1) // block) * block
            payload_directories.update(str(x) for x in PurePosixPath(rel).parents if str(x) != ".")
    directory_count += len(payload_directories) + len(roots) + 4
    metadata = sum(p.stat().st_size for p in reference_paths.values()) + Path(pins).stat().st_size
    metadata += sum(len(encoded(x)) for x in (snapshots, result["modules"], result["membership"],
                                             result["cohorts"], result["scope"]))
    # Per-entry directory/journal allowance, plus bounded own metadata overhead.
    metadata_reserve = metadata + journal_bytes + (directory_count + actions + 32) * block + 16 * 1024**2
    policy = plan["storage"]
    need(copy_bytes <= policy["maximum_copy_bytes"], "Explicit original-byte copy budget exceeded")
    needed = copy_allocation + metadata_reserve + policy["minimum_free_after_bytes"]
    free = shutil.disk_usage(out_parent).free
    need(free >= needed, "Insufficient fresh space for full original evidence preservation")
    if fs.f_files:
        need(fs.f_favail >= actions - link_count + directory_count + 1024, "Insufficient free inodes")
    return {
        "schema": "e8-fanin-storage-preflight-v1", "mode": policy["mode"],
        "source_roots": {key: str(value) for key, value in roots.items()},
        "logical_file_actions": actions, "immutable_hardlink_actions": link_count,
        "exact_copy_actions": actions - link_count, "exact_copy_bytes": copy_bytes,
        "copy_allocation_bound": copy_allocation, "metadata_reserve_bytes": metadata_reserve,
        "journal_byte_bound": journal_bytes,
        "directory_count_bound": directory_count, "free_bytes_observed": free,
        "required_free_bytes": needed, "minimum_free_after_bytes": policy["minimum_free_after_bytes"],
        "all_original_tree_paths_retained": True, "original_files_modified": False,
    }

def materialize_file(source, target, binding, journal, reserve):
    """Fresh link to immutable same-device bytes, or fresh exact independent copy."""
    source, target = Path(source), Path(target)
    checked_file(source, binding["sha256"], binding["bytes"])
    target.parent.mkdir(parents=True, exist_ok=True)
    need(target.parent.resolve() == target.parent.absolute() and not os.path.lexists(target),
         "Unsafe or existing materialization target")
    link = immutable_link_possible(source, binding, target.parent.stat().st_dev)
    needed = reserve + (0 if link else binding["bytes"]) + 8192
    need(shutil.disk_usage(target.parent).free >= needed, "Storage reserve consumed by another operation")
    before = source.lstat()
    if link:
        os.link(source, target, follow_symlinks=False)
        after = target.lstat()
        need((before.st_dev, before.st_ino) == (after.st_dev, after.st_ino) and
             stat.S_ISREG(after.st_mode) and not (after.st_mode & 0o222), "Immutable hardlink mismatch")
        method = "FRESH_IMMUTABLE_HARDLINK"
    else:
        with source.open("rb") as incoming, target.open("xb") as outgoing:
            shutil.copyfileobj(incoming, outgoing, 1048576)
            outgoing.flush(); os.fsync(outgoing.fileno())
        need(target.stat().st_nlink == 1, "Copied target unexpectedly linked")
        target.chmod(binding["mode"])
        method = "FRESH_EXACT_COPY"
    checked_file(target, binding["sha256"], binding["bytes"])
    checked_file(source, binding["sha256"], binding["bytes"])
    after = source.lstat()
    need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_mode) ==
         (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_mode),
         "Original source changed during materialization")
    need(stat.S_IMODE(target.lstat().st_mode) == binding["mode"], "Original file mode changed")
    fsync_directory(target.parent)
    entry = {"source": str(source), "target": str(target), "method": method, **binding}
    journal.write(json.dumps(entry, sort_keys=True) + "\n"); journal.flush(); os.fsync(journal.fileno())
    return method

def clone_tree(source, target, snapshot, journal, reserve):
    need(not os.path.lexists(target), "Original evidence destination already exists")
    Path(target).mkdir(parents=True, mode=0o700)
    for rel in sorted(snapshot["directories"], key=lambda x: (x.count("/"), x)):
        if rel:
            file_at(target, rel).mkdir(mode=0o700, exist_ok=False)
    counts = {"FRESH_IMMUTABLE_HARDLINK": 0, "FRESH_EXACT_COPY": 0}
    for rel, binding in snapshot["files"].items():
        method = materialize_file(file_at(source, rel), file_at(target, rel), binding, journal, reserve)
        counts[method] += 1
    for rel in sorted(snapshot["directories"], key=lambda x: (x.count("/"), x), reverse=True):
        directory = file_at(target, rel) if rel else Path(target)
        directory.chmod(snapshot["directories"][rel]); fsync_directory(directory)
    need(tree_snapshot(source) == snapshot and tree_snapshot(target) == snapshot,
         "Original evidence tree changed or copy differs")
    return counts

def all_regular_files(root, include_directories=False):
    root = canonical_root(root)
    files, seen_directories = set(), set()
    for current, directories, names in os.walk(root, followlinks=False):
        current = Path(current)
        for name in directories:
            path = current / name
            need(stat.S_ISDIR(path.lstat().st_mode) and not path.is_symlink(), "Output symlink/special directory")
            seen_directories.add(path.relative_to(root).as_posix())
        for name in names:
            path = current / name
            need(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(), "Output symlink/special file")
            files.add(path.relative_to(root).as_posix())
    return (files, seen_directories) if include_directories else files


def load_prior():
    """Load exactly the original controller, with both unchanged adjacent histories."""
    base = Path(__file__).resolve().parent
    for name, pin in HISTORY_BINDINGS.items():
        checked_file(base / name, pin["sha256"], pin["bytes"])
    path = checked_file(base / PRIOR_FILENAME, PRIOR_BINDING["sha256"], PRIOR_BINDING["bytes"])
    spec = importlib.util.spec_from_file_location("fixed_fifth_original_279f", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    need(helper.MAX_CHAIN_DEPTH == MAX_CHAIN_DEPTH and
         helper.UTILITY_SHA == PLAN_FIXED["utility_sha256"] and
         helper.LEGACY_SHA == PLAN_FIXED["legacy_intake_sha256"],
         "Original validator API identity changed")
    return helper


def plan_shape(plan):
    need(isinstance(plan, dict) and set(plan) == set(PLAN_FIXED) | {"intake_sha256"},
         "Unexpected fixed append plan fields")
    need({k: v for k, v in plan.items() if k != "intake_sha256"} == PLAN_FIXED,
         "Fixed accepted parent, native context, references or limits changed")
    need(plan["intake_path"] == SELF_PATH and plan["intake_sha256"] == sha(__file__),
         "Current recovery controller is not exactly selected")
    digest_string(plan["intake_sha256"])


def controls(repo, plan):
    runtime_guard()
    plan_shape(plan)
    prior = load_prior()
    for pk, hk in (("utility_path", "utility_sha256"), ("legacy_intake_path", "legacy_intake_sha256")):
        checked_file(file_at(repo, plan[pk]), plan[hk])
    return prior


def utility(repo, plan):
    plan_shape(plan)
    return load_prior().utility(repo, plan)


def reference_documents(root, plan, stored=False):
    docs, paths = {}, {}
    for key, filename in REFERENCE_NAMES.items():
        binding = descriptor(plan[key])
        path = Path(root) / "metadata" / filename if stored else file_at(root, binding["path"])
        checked_file(path, binding["sha256"], binding["bytes"])
        docs[key], paths[key] = read_json(path), path
    profile = docs["composition_profile"]
    need(profile["schema"] == "p196.e8-fixed-fifth-on-sixth626-append-profile.v1",
         "Wrong fixed append profile")
    for key, source in (("required_evidence", profile["fifth"]["required104"]),
                        ("fifth_acceptance", profile["fifth"]["admission"]),
                        ("parent_acceptance", profile["parent"]["admission"]),
                        ("validation_plan", profile["fifth"]["validation_plan"])):
        need(plan[key]["sha256"] == source["sha256"] and plan[key]["bytes"] == source["bytes"],
             "Fixed reference identity changed: " + key)
    need(docs["fifth_acceptance"]["status"] == "ACCEPTED_STRICT_NATIVE_SAME_OBJECT_REPLAY_IMPORTED_AXIOM_AUDIT" and
         docs["fifth_acceptance"]["module"] == profile["module"] and
         docs["parent_acceptance"]["actual_input"]["pairs"] == 625,
         "Exact accepted source or parent authority changed")
    need(docs["validation_plan"]["intake_sha256"] == PRIOR_BINDING["sha256"] and
         docs["validation_plan"]["transport_artifact"] == profile["fifth"]["transport_artifact"],
         "Fifth must be checked in the unchanged original native context")
    return docs, paths


def fixed_root(root, binding):
    root = canonical_root(root)
    for name, key in (("source_pins.json", "plan"), ("intake_receipt.json", "receipt"), ("modules.json", "map")):
        pin = binding[key]
        checked_file(root / name, pin["sha256"], pin["bytes"])
    return read_json(root / "source_pins.json"), read_json(root / "modules.json")


def subtree_snapshot(snapshot, prefix):
    relative(prefix)
    lead = prefix + "/"
    need(prefix in snapshot["directories"], "Missing complete preserved subtree")
    return {"files": {n[len(lead):]: b for n, b in snapshot["files"].items() if n.startswith(lead)},
            "directories": {"": snapshot["directories"][prefix],
                            **{n[len(lead):]: b for n, b in snapshot["directories"].items() if n.startswith(lead)}}}


def dependency_order(import_list, modules):
    active, done, order = set(), set(), []
    def visit(name):
        if not name.startswith("P196.") or name in done:
            return
        need(name in modules and name not in active, "Missing or cyclic original dependency")
        active.add(name)
        for dep in modules[name]["imports"]:
            visit(dep)
        active.remove(name); done.add(name); order.append(name)
    for name in import_list:
        visit(name)
    return order


def recover_shared_carry(prior, roots, parent_plan, fifth_plan, util, profile, snapshots, depth):
    """Freshly validate the exact Carry624 once; retain both unchanged625 verifiers."""
    carry_roots = {key: canonical_root(root / "parent_intake") for key, root in roots.items()}
    need(set(carry_roots) == {"parent", "fifth"}, "Unexpected shared Carry roots")
    original = profile["original_native_input"]
    parent_carry_plan, parent_carry_map = fixed_root(carry_roots["parent"], original)
    fifth_carry_plan, fifth_carry_map = fixed_root(carry_roots["fifth"], original)
    need(parent_carry_plan == fifth_carry_plan and parent_carry_map == fifth_carry_map and
         len(parent_carry_map) == 624, "Shared Carry624 complete plan/map differ")
    need(subtree_snapshot(snapshots["parent"], "parent_intake") ==
         subtree_snapshot(snapshots["fifth"], "parent_intake"),
         "Shared Carry624 complete original trees differ")
    need(parent_carry_plan["intake_path"] == prior.SELF_PATH and
         parent_carry_plan["intake_sha256"] == prior.PRIOR_REUSE_AFTER622_SHA and
         sha(carry_roots["parent"] / "source_pins.json") == prior.CARRY624_PARENT_PLAN_SHA,
         "Only the fixed original Carry624 profile permits local sharing")
    helper = prior.sibling_storage_helper()
    before = helper.tree_snapshot(carry_roots["parent"])
    prior._progress("fixed_fifth626_before_shared_carry624_recovery")
    context = prior._validated_parent_context(
        carry_roots["parent"], parent_carry_plan, util, depth, before)
    need(context is not None, "Fixed Carry624 fresh validation did not produce a context")
    baseline = context["result"]
    need(set(baseline) == {"modules", "payload", "receipt", "receipt_path", "master",
                          "forest_ancestry", "original_cohort_receipts"},
         "Unexpected Carry624 returned metadata or paths")
    need(context["marker"] is prior._PARENT_REUSE_MARKER and
         context["depth"] == depth and context["result"] is baseline,
         "Fresh same-process Carry624 context identity changed")
    need(context["parent_profile"]["source_plan_sha256"] == prior.CARRY624_PARENT_PLAN_SHA,
         "Fresh context is not the fixed original Carry624")
    metadata = {key: value for key, value in baseline.items()
                if key not in ("payload", "receipt_path")}
    metadata_json = json.dumps(metadata, sort_keys=True, allow_nan=False)
    relocated = prior.parse(metadata_json)
    relocated["payload"] = carry_roots["fifth"] / "payload"
    relocated["receipt_path"] = carry_roots["fifth"] / "intake_receipt.json"
    restored = dict(relocated)
    restored["payload"] = carry_roots["parent"] / "payload"
    restored["receipt_path"] = carry_roots["parent"] / "intake_receipt.json"
    need(prior._parent_result_identity(restored) == context["result_identity"],
         "Carry624 relocation changed metadata beyond its two returned paths")
    relocated_profile = prior._parent_reuse_profile(
        carry_roots["fifth"], fifth_carry_plan, relocated, depth)
    need(relocated_profile is not None and relocated_profile == context["parent_profile"],
         "Relocated Carry624 original profile differs")
    relocated_context = dict(context)
    relocated_context.update(root=str(carry_roots["fifth"]), result=relocated,
                             result_identity=prior._parent_result_identity(relocated),
                             parent_profile=relocated_profile)
    prior._progress("fixed_fifth626_after_shared_carry624_recovery")
    results = {}
    for key, current_plan, current_context in (
            ("parent", parent_plan, context), ("fifth", fifth_plan, relocated_context)):
        prior._progress("fixed_fifth626_before_original_" + key + "625_verification")
        results[key] = prior.verify_result(
            roots[key], current_plan, util, depth,
            read_json(roots[key] / "intake_receipt.json"),
            validated_parent=current_context)
        prior._progress("fixed_fifth626_after_original_" + key + "625_verification")
    need(prior._parent_result_identity(baseline) == context["result_identity"] and
         prior._parent_result_identity(relocated) == relocated_context["result_identity"],
         "A validated Carry624 result changed during direct625 verification")
    return results["parent"], results["fifth"]


def validate_inputs(roots, plan, util, docs, snapshots, depth=0):
    need(type(depth) is int and 0 <= depth < MAX_CHAIN_DEPTH - 20, "Explicit finite composition depth")
    need(set(roots) == set(snapshots) == {"parent", "fifth"}, "Exactly one output parent and one Fifth evidence branch")
    prior = controls(Path.cwd().resolve(), plan)
    profile, required = docs["composition_profile"], docs["required_evidence"]
    for key, root in roots.items():
        need(tree_snapshot(root) == snapshots[key], "Pre-validation snapshot mismatch: " + key)
    parent_plan, parent_map = fixed_root(roots["parent"], profile["parent"])
    fifth_plan = read_json(roots["fifth"] / "source_pins.json")
    checked_file(roots["fifth"] / "source_pins.json",
                 profile["fifth"]["validation_plan"]["sha256"], profile["fifth"]["validation_plan"]["bytes"])
    need(fifth_plan == docs["validation_plan"], "Unexpected Fifth validation plan")
    parent, fifth = recover_shared_carry(
        prior, roots, parent_plan, fifth_plan, util, profile, snapshots, depth + 1)
    need(parent["modules"] == parent_map and len(parent_map) == 625, "Actual Sixth625 recovery changed")
    need(parent["receipt"]["ancestry"] == parent["forest_ancestry"] == profile["parent_ancestry"],
         "Actual Sixth625 ancestry changed")
    original = profile["original_native_input"]
    parent_carry_plan, carry = fixed_root(roots["parent"] / "parent_intake", original)
    child_carry_plan, child_carry = fixed_root(roots["fifth"] / "parent_intake", original)
    need(parent_carry_plan == child_carry_plan and carry == child_carry and len(carry) == 624,
         "The original Carry624 contexts differ")
    need(subtree_snapshot(snapshots["parent"], "parent_intake") ==
         subtree_snapshot(snapshots["fifth"], "parent_intake"),
         "Every original Carry624 file and directory must be identical in both retained contexts")
    name, sixth_name = profile["module"], profile["sixth_module"]
    need(name not in parent_map and set(parent_map) - set(carry) == {sixth_name},
         "Only accepted Sixth extends the preserved original Carry map")
    for old_name, record in carry.items():
        need(parent_map[old_name] == record and fifth["modules"][old_name] == record,
             "An original full module record changed: " + old_name)
    need(set(fifth["modules"]) == set(carry) | {name} and len(fifth["modules"]) == 625,
         "The validation branch contains an extra, missing or substituted target")
    need(fifth["modules"][name] == profile["fifth"]["expected_complete_record"],
         "Original Fifth source/object/provenance record changed")
    basis = roots["fifth"] / "proof_basis"
    for filename, key in (("execution.json", "master"), ("source_pins.json", "source_plan"),
                          ("target-0.json", "target_receipt")):
        pin = profile["fifth"][key]
        checked_file(basis / filename, pin["sha256"], pin["bytes"])
    master, source_plan = read_json(basis / "execution.json"), read_json(basis / "source_pins.json")
    contract = {"pairs": 624, "source_plan_sha256": original["plan"]["sha256"],
                "intake_receipt_sha256": original["receipt"]["sha256"],
                "modules_sha256": original["map"]["sha256"]}
    need(master == fifth["master"] and master["native_input_contract"] == source_plan["native_input"] == contract,
         "The Fifth native context must remain exactly Carry624")
    need(master["verified_import_bindings"] == carry and
         master["native_context"] == profile["fifth"]["original_native_context"],
         "Original full proof bindings or native source context changed")
    need(master["status"] == master["proof_gate_status"] == "passed" and
         master["completed_targets"] == source_plan["target_order"] == [name] and
         master["existing_pairs_compilation"] is False and master["existing_pairs_replay"] is False,
         "Original Fifth passed-target status or no-repetition evidence changed")
    need(source_plan["runtime"] == parent_plan["runtime"] == plan["runtime"] and
         source_plan["limits"] == parent_plan["limits"] == plan["limits"] and
         master["compiler_sha256"] == plan["runtime"]["compiler_sha256"] and
         master["checker_sha256"] == plan["runtime"]["checker_sha256"],
         "Runtime/compiler/checker or original limits mismatch")
    selected = fifth["modules"][name]
    order = dependency_order(selected["imports"], carry)
    need(order == profile["derived_required_order"] and len(order) == required["count"] == 104 and
         set(order) == set(required["records"]) == set(required["per_target"][name]),
         "The exact independently derived104 import closure changed")
    for dep in order:
        need(required["records"][dep] == carry[dep] == parent_map[dep],
             "Original/current full required record mismatch: " + dep)
    source = file_at(fifth["payload"], selected["source"])
    need(source.stat().st_size == profile["fifth"]["source"]["bytes"] and
         sha(source) == profile["fifth"]["source"]["sha256"] and
         file_at(fifth["payload"], selected["object"]).stat().st_size == profile["fifth"]["object"]["bytes"],
         "Selected admitted Fifth source/object dimensions changed")
    text = source.read_text()
    for public in profile["fifth"]["public_types"]:
        need(public["header"] in text, "Admitted complete public type changed")
    modules = dict(parent_map); modules[name] = selected
    owners = {n: ("parent", record) for n, record in parent_map.items()}
    owners[name] = ("fifth", selected)
    for n, record in modules.items():
        need(all(dep in modules for dep in record["imports"] if dep.startswith("P196.")),
             "Output import graph is not closed: " + n)
    need(len(modules) == 626 and all(modules[n] == record for n, record in parent_map.items()),
         "The output is not the exact625 parent plus one Fifth record")
    membership = {n: {"owner": owner, "complete_record_unchanged": True,
                      "source": record["source"], "source_sha256": record["source_sha256"],
                      "object": record["object"], "object_sha256": record["object_sha256"],
                      "original_native_input_map_sha256": (original["map"]["sha256"] if n == name
                                                           else record.get("provenance", {}).get("original_input_map_sha256"))}
                  for n, (owner, record) in owners.items()}
    cohorts = {"parent": {"relative_root": "provenance/common_parent", "intake": plan["common_parent"],
                          "admission": profile["parent"]["admission"], "records_preserved": 625},
               "fifth": {"relative_root": "provenance/cohorts/fifth",
                         "validation_source_plan_sha256": profile["fifth"]["validation_plan"]["sha256"],
                         "validation_receipt_sha256": sha(fifth["receipt_path"]),
                         "original_native_input": contract,
                         "original_master": profile["fifth"]["master"],
                         "original_target_receipt": profile["fifth"]["target_receipt"],
                         "accepted_source": profile["fifth"]["source"], "accepted_object": profile["fifth"]["object"],
                         "admission": profile["fifth"]["admission"], "only_appended_module": name,
                         "original_context_relabelled": False}}
    need(fifth["forest_ancestry"]["maximum_effective_ancestry_depth"] == 19,
         "Unexpected original Fifth validation ancestry")
    ancestry = {"kind": "FIXED_FIFTH_FROM_CARRY624_APPENDED_TO_ACTUAL_SIXTH625",
                "single_output_parent": plan["common_parent"],
                "parent_ancestry": parent["forest_ancestry"],
                "original_fifth_ancestry": fifth["forest_ancestry"],
                "original_fifth_native_input": contract,
                "maximum_input_ancestry_depth": 19, "composition_layers": 1,
                "maximum_effective_ancestry_depth": 20, "native_edge_above625": False}
    scope = {"pairs": 626, "reused_existing_pairs": 625, "appended_records": [name],
             "single_output_parent": plan["common_parent"], "original_fifth_native_input": contract,
             "required_fifth_imports": order, "all624_full_records_identical": True,
             "all625_parent_records_preserved": True, "all_original_bytes_retained": True,
             "new_mathematical_results_in_this_intake": 0, "compilers_invoked": 0,
             "checkers_invoked": 0, "graph_queries_invoked": 0, "ancestry": ancestry}
    for key, root in roots.items():
        need(tree_snapshot(root) == snapshots[key], "Input changed during complete original validation: " + key)
    return {"modules": modules, "owners": owners, "membership": membership, "cohorts": cohorts, "scope": scope}

def verify_output(directory, plan, result, snapshots, receipt):
    directory = canonical_root(directory)
    need(receipt["schema"] == RECEIPT_SCHEMA and receipt["status"] == INTAKE_STATUS,
         "No completed fixed Fifth626 metadata receipt")
    need(receipt["execution_mode"] == "metadata_only" and
         receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0,
         "Unexpected proof/query execution claim")
    need(not any(k in receipt for k in ("master", "chain_length", "completed_targets", "workflow_run")),
         "Synthetic proof master or serial chain is forbidden")
    need(receipt["source_plan_sha256"] == sha(directory / "source_pins.json") and
         read_json(directory / "source_pins.json") == plan, "Own original source plan changed")
    need(receipt["base_forest_intake"] == plan["common_parent"] and
         receipt["composition_profile_sha256"] == PROFILE_BINDING["sha256"] and
          receipt["ancestry"] == result["scope"]["ancestry"] and
         receipt["direct_input_validation_calls"] == len(plan["cohorts"]) + 1,
         "Original parent/cohort evidence binding mismatch")
    need(receipt["all_original_chains_preserved"] is True and receipt["original_entries_unchanged"] is True and
         receipt["new_mathematical_results_in_this_intake"] == 0, "Improper Fifth626 composition description")
    need(receipt["pairs"] == len(result["modules"]) and
         receipt["reused_existing_pair_count"] == plan["common_parent"]["pairs"] and
         receipt["accepted_target_count"] == len(result["modules"]) - plan["common_parent"]["pairs"],
         "Actual derived module counts differ")
    need(receipt["modules_sha256"] == sha(directory / "modules.json"), "Combined map hash differs")
    for key, filename in OUTPUT_JSON.items():
        need(read_json(directory / filename) == result[key], "Derived original-evidence view differs: " + key)
    need(receipt["original_fifth_native_input"] == result["scope"]["original_fifth_native_input"] and
         receipt["only_appended_module"] == result["scope"]["appended_records"][0] and
         receipt["unchanged_original_validator_sha256"] == PRIOR_BINDING["sha256"] and
         receipt["native_edge_above625"] is False, "Fixed original-context append receipt changed")
    roots = saved_roots(directory, plan)
    expected = {"source_pins.json", "intake_receipt.json", "evidence_trees.json", "storage_plan.json",
                "storage_receipt.json", "storage_journal.jsonl"} | set(OUTPUT_JSON.values())
    expected |= {"metadata/" + name for name in REFERENCE_NAMES.values()}
    for key, root in roots.items():
        need(tree_snapshot(root) == snapshots[key], "Preserved original evidence tree changed")
        prefix = root.relative_to(directory).as_posix() + "/"
        expected.update(prefix + name for name in snapshots[key]["files"])
    need(read_json(directory / "evidence_trees.json") == snapshots, "Original tree snapshots differ")
    for name, (owner, binding) in result["owners"].items():
        for key, hash_key in (("source", "source_sha256"), ("object", "object_sha256")):
            path = file_at(directory / "payload", binding[key])
            identity = snapshots[owner]["files"]["payload/" + binding[key]]
            checked_file(path, binding[hash_key], identity["bytes"])
            need(stat.S_IMODE(path.lstat().st_mode) == identity["mode"], "Payload mode differs")
            expected.add("payload/" + binding[key])
        need(imports(file_at(directory / "payload", binding["source"])) == binding["imports"], "Payload imports differ")
    actual_files, actual_directories = all_regular_files(directory, include_directories=True)
    expected_directories = {str(parent) for name in expected for parent in PurePosixPath(name).parents
                            if str(parent) != "."}
    for key, root in roots.items():
        prefix = root.relative_to(directory).as_posix()
        expected_directories.update(prefix + "/" + name if name else prefix
                                    for name in snapshots[key]["directories"])
    need(actual_files == expected and actual_directories == expected_directories,
         "Unexpected or missing union output file/directory")
    records = receipt["own_file_bindings"]
    own = expected - {"intake_receipt.json"} - {
        name for name in expected if name.startswith("provenance/") or name.startswith("payload/")}
    need(set(records) == own, "Own metadata manifest differs")
    for name in own:
        path = file_at(directory, name)
        need(records[name] == {"bytes": path.stat().st_size, "sha256": sha(path)}, "Own metadata changed")
    stored = read_json(directory / "storage_receipt.json")
    need(stored["status"] == "FULL_ORIGINAL_TREES_MATERIALIZED" and
         stored["original_files_modified"] is False and stored["omitted_original_files"] == 0,
         "Incomplete original evidence materialization")
    need(stored["journal_sha256"] == sha(directory / "storage_journal.jsonl") and
         stored["preflight_sha256"] == sha(directory / "storage_plan.json"), "Storage evidence binding differs")

def recovered(directory, plan, util, depth=0):
    """Gate-compatible original-evidence API; no invented master or serial chain."""
    runtime_guard()
    directory = canonical_root(directory)
    plan_shape(plan); controls(Path.cwd().resolve(), plan)
    need(read_json(directory / "source_pins.json") == plan, "Supplied intake plan differs")
    receipt = read_json(directory / "intake_receipt.json")
    need(receipt["status"] == INTAKE_STATUS, "Failed or unfinished intake")
    docs, _ = reference_documents(directory, plan, stored=True)
    roots = saved_roots(directory, plan)
    snapshots = read_json(directory / "evidence_trees.json")
    need(set(snapshots) == set(roots), "Original evidence root inventory differs")
    for key, root in roots.items():
        need(tree_snapshot(root) == snapshots[key], "Original preserved tree mismatch")
    result = validate_inputs(roots, plan, util, docs, snapshots, depth)
    verify_output(directory, plan, result, snapshots, receipt)
    return {"modules": result["modules"], "payload": directory / "payload", "receipt": receipt,
            "receipt_path": directory / "intake_receipt.json",
            "original_cohort_receipts": result["cohorts"], "membership": result["membership"],
            "forest_ancestry": result["scope"]["ancestry"]}

def validation_phase_limits(plan):
    """Keep the same inherited per-process limits; do not reset any wall timer."""
    limits = {
        "cpu": list(resource.getrlimit(resource.RLIMIT_CPU)),
        "address_space": list(resource.getrlimit(resource.RLIMIT_AS)),
        "core": list(resource.getrlimit(resource.RLIMIT_CORE)),
        "affinity": sorted(os.sched_getaffinity(0)),
    }
    need(limits["cpu"] == [plan["limits"]["proof_action_cpu_seconds"]] * 2 and
         limits["address_space"] == [plan["limits"]["address_space_bytes"]] * 2 and
         limits["core"] == [0, 0] and
         len(limits["affinity"]) == plan["limits"]["cpu_affinity_count"] == 1,
         "Metadata validation phase inherited limits differ")
    return limits


def validation_phase_identity(roots, plan, util, docs, snapshots, pins, pins_sha256,
                              reference_paths, depth):
    """Bind complete fixed inputs and paths, without an external validation receipt."""
    runtime_guard()
    plan_shape(plan)
    need(set(roots) == set(snapshots) == {"parent", "fifth"} and
         set(reference_paths) == set(docs) == set(REFERENCE_NAMES),
         "Metadata validation input membership differs")
    checked_file(pins, pins_sha256)
    need(read_json(pins) == plan, "Metadata validation plan bytes changed")
    utility_path = Path(util.__file__).resolve()
    checked_file(utility_path, plan["utility_sha256"])
    references = {}
    for key, path in reference_paths.items():
        binding = descriptor(plan[key])
        checked_file(path, binding["sha256"], binding["bytes"])
        need(read_json(path) == docs[key], "Metadata validation reference changed: " + key)
        references[key] = {"absolute_path": str(Path(path).absolute()), "binding": binding}
    value = {
        "schema": "e8-fixed-fifth626-validation-phase-inputs-v1",
        "controller_sha256": sha(__file__),
        "source_repo": str(canonical_root(Path.cwd())),
        "root_paths": {key: str(canonical_root(root)) for key, root in roots.items()},
        "pins_path": str(Path(pins).absolute()),
        "pins_sha256": pins_sha256,
        "plan": plan,
        "utility_path": str(utility_path),
        "utility_sha256": plan["utility_sha256"],
        "reference_files": references,
        "reference_documents": docs,
        "complete_original_snapshots": snapshots,
        "depth": depth,
        "inherited_limits": validation_phase_limits(plan),
    }
    return hashlib.sha256(encoded(value)).hexdigest()


def validation_phase_result(value):
    """Reverse only the JSON encoding of the original owners tuples."""
    need(isinstance(value, dict) and
         set(value) == {"modules", "owners", "membership", "cohorts", "scope"} and
         all(isinstance(part, dict) for part in value.values()),
         "Unexpected metadata validation result schema")
    result = dict(value)
    owners = {}
    need(set(value["owners"]) == set(value["modules"]), "Validation owner set differs")
    for name, pair in value["owners"].items():
        need(isinstance(pair, list) and len(pair) == 2 and
             pair[0] in ("parent", "fifth") and isinstance(pair[1], dict) and
             pair[1] == value["modules"][name], "Validation owner record differs")
        owners[name] = (pair[0], pair[1])
    result["owners"] = owners
    return result


def validate_inputs_phase(roots, plan, util, docs, snapshots, pins, pins_sha256,
                          reference_paths, depth=0):
    """Fresh metadata validation child; creator still performs every output check.

    CPU accounting is deliberately split: this validation child and the creator
    each retain the same inherited hardCPU1200 limit. Affinity, memory and the
    caller's existing wall deadline are not changed. No persisted receipt or
    previous validation result can enter this live anonymous-pipe protocol.
    """
    binding = validation_phase_identity(
        roots, plan, util, docs, snapshots, pins, pins_sha256, reference_paths, depth)
    nonce = os.urandom(32).hex()
    maximum = 64 * 1024**2
    read_fd, write_fd = os.pipe()
    os.set_inheritable(read_fd, False)
    os.set_inheritable(write_fd, False)
    sys.stdout.flush(); sys.stderr.flush()
    try:
        pid = os.fork()
    except BaseException:
        os.close(read_fd); os.close(write_fd)
        raise
    if pid == 0:
        os.close(read_fd)
        code = 1
        try:
            need(validation_phase_identity(
                roots, plan, util, docs, snapshots, pins, pins_sha256,
                reference_paths, depth) == binding, "Validation child inputs differ")
            result = validate_inputs(roots, plan, util, docs, snapshots, depth)
            need(validation_phase_identity(
                roots, plan, util, docs, snapshots, pins, pins_sha256,
                reference_paths, depth) == binding, "Validation child inputs changed")
            packet = {"schema": "e8-fixed-fifth626-validation-phase-result-v1",
                      "status": "PASS_METADATA_VALIDATION", "nonce": nonce,
                      "binding_sha256": binding, "result": result}
            # Preserve dictionary iteration order used by the unchanged creator.
            payload = (json.dumps(packet, indent=2, sort_keys=False,
                                  allow_nan=False) + "\n").encode("utf-8")
            need(0 < len(payload) <= maximum, "Validation result exceeds IPC bound")
            round_trip = validation_phase_result(parse(payload)["result"])
            need(round_trip == result and
                 json.dumps(round_trip, sort_keys=False, allow_nan=False) ==
                 json.dumps(result, sort_keys=False, allow_nan=False),
                 "Validation result values or iteration order changed in JSON")
            header = (str(len(payload)) + " " +
                      hashlib.sha256(payload).hexdigest() + "\n").encode("ascii")
            with os.fdopen(write_fd, "wb") as stream:
                stream.write(header); stream.write(payload); stream.flush()
            code = 0
        except BaseException:
            traceback.print_exc()
        finally:
            try:
                sys.stdout.flush(); sys.stderr.flush()
            except BaseException:
                code = 1
            finally:
                os._exit(code)
    os.close(write_fd)
    reaped = False
    try:
        with os.fdopen(read_fd, "rb") as stream:
            header = stream.readline(128)
            match = re.fullmatch(rb"([1-9][0-9]{0,8}) ([0-9a-f]{64})\n", header)
            need(match is not None, "Missing or malformed validation child frame")
            length = int(match.group(1))
            need(length <= maximum, "Validation child frame exceeds IPC bound")
            payload = stream.read(length + 1)
            need(len(payload) == length and
                 hashlib.sha256(payload).hexdigest().encode("ascii") == match.group(2),
                 "Validation child frame length or hash mismatch")
        waited, status = os.waitpid(pid, 0)
        reaped = True
        need(waited == pid and os.WIFEXITED(status) and os.WEXITSTATUS(status) == 0,
             "Metadata validation child did not exit successfully")
        packet = parse(payload)
        need(isinstance(packet, dict) and
             set(packet) == {"schema", "status", "nonce", "binding_sha256", "result"} and
             packet["schema"] == "e8-fixed-fifth626-validation-phase-result-v1" and
             packet["status"] == "PASS_METADATA_VALIDATION" and packet["nonce"] == nonce and
             packet["binding_sha256"] == binding,
             "Stale or substituted metadata validation child result")
        need(validation_phase_identity(
            roots, plan, util, docs, snapshots, pins, pins_sha256,
            reference_paths, depth) == binding, "Creator inputs changed during validation")
        result = validation_phase_result(packet["result"])
        print(json.dumps({"schema": "e8-fixed-fifth626-validation-phase-receipt-v1",
                          "status": "FRESH_CHILD_VALIDATION_PASS",
                          "binding_sha256": binding, "result_sha256": hashlib.sha256(payload).hexdigest(),
                          "result_bytes": len(payload), "child_exit_code": 0,
                          "same_inherited_per_process_limits": True,
                          "cpu_accounting": "SEPARATE_VALIDATION_CHILD_AND_CREATOR",
                          "caller_wall_limit_reset": False,
                          "persisted_validation_receipt_reused": False}, sort_keys=True), flush=True)
        return result
    finally:
        if not reaped:
            try:
                os.kill(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            os.waitpid(pid, 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins", required=True)
    parser.add_argument("--pins-sha256", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--parent-intake", required=True)
    parser.add_argument("--references-root", required=True)
    parser.add_argument("--child-intake", action="append", required=True, metavar="ID=PATH")
    args = parser.parse_args()
    runtime_guard()
    repo = Path.cwd().resolve()
    pins = Path(args.pins).absolute()
    checked_file(pins, digest_string(args.pins_sha256))
    plan = read_json(pins)
    plan_shape(plan); controls(repo, plan)
    roots = {"parent": canonical_root(args.parent_intake)}
    for entry in args.child_intake:
        cid, separator, raw = entry.partition("=")
        need(separator and cid != "parent" and cid not in roots, "Duplicate or malformed child mapping")
        roots[cid] = canonical_root(raw)
    need(set(roots) == {"parent"} | {c["id"] for c in plan["cohorts"]}, "Missing or extra original child input")
    need(len(set(roots.values())) == len(roots), "Same input directory used twice")
    out = Path(os.path.abspath(args.out))
    canonical_root(out.parent)
    need(not os.path.lexists(out), "Every prior attempt must be preserved")
    need(not out.is_relative_to(repo) and not repo.is_relative_to(out), "Output cannot overlap source repository")
    for incoming in list(roots.values()) + [pins.parent]:
        need(not out.is_relative_to(incoming) and not incoming.is_relative_to(out), "Output overlaps an original input")
    need(shutil.disk_usage(out.parent).free >= 2 * 1024**2, "No space for initial failure receipt")
    out.mkdir(mode=0o700)
    receipt_path = out / "intake_receipt.json"
    receipt = {
        "schema": RECEIPT_SCHEMA, "status": "starting", "execution_mode": "metadata_only",
        "compilers_invoked": 0, "checkers_invoked": 0, "graph_queries_invoked": 0,
        "source_plan_sha256": args.pins_sha256,
    }
    write_json(receipt_path, receipt)
    try:
        docs, reference_paths = reference_documents(canonical_root(args.references_root), plan)
        # Source validation and the fresh-space requirement precede all large
        # evidence materialization. Failures retain the initial owned receipt.
        snapshots = {key: tree_snapshot(path) for key, path in roots.items()}
        util = utility(repo, plan)
        result = validate_inputs_phase(roots, plan, util, docs, snapshots,
                                       pins, args.pins_sha256, reference_paths)
        storage = storage_preflight(out, roots, snapshots, result, plan, reference_paths, pins)
        with (out / "source_pins.json").open("xb") as stream:
            stream.write(pins.read_bytes()); stream.flush(); os.fsync(stream.fileno())
        write_json(out / "storage_plan.json", storage)
        write_json(out / "evidence_trees.json", snapshots)
        destinations = saved_roots(out, plan)
        materialized = {"FRESH_IMMUTABLE_HARDLINK": 0, "FRESH_EXACT_COPY": 0}
        reserve = plan["storage"]["minimum_free_after_bytes"]
        with (out / "storage_journal.jsonl").open("x", encoding="utf-8") as journal:
            for key, source in roots.items():
                counts = clone_tree(source, destinations[key], snapshots[key], journal, reserve)
                for method in counts:
                    materialized[method] += counts[method]
            for name, (owner, binding) in result["owners"].items():
                for key in ("source", "object"):
                    relative_payload = "payload/" + binding[key]
                    identity = snapshots[owner]["files"][relative_payload]
                    method = materialize_file(file_at(roots[owner], relative_payload),
                                              file_at(out, relative_payload), identity, journal, reserve)
                    materialized[method] += 1
        need(materialized["FRESH_IMMUTABLE_HARDLINK"] == storage["immutable_hardlink_actions"] and
             materialized["FRESH_EXACT_COPY"] == storage["exact_copy_actions"], "Storage actions differ from preflight")
        metadata = out / "metadata"; metadata.mkdir()
        for key, source in reference_paths.items():
            target = metadata / REFERENCE_NAMES[key]
            with target.open("xb") as stream:
                stream.write(source.read_bytes()); stream.flush(); os.fsync(stream.fileno())
            checked_file(target, plan[key]["sha256"], plan[key]["bytes"])
        for key, filename in OUTPUT_JSON.items():
            write_json(out / filename, result[key])
        write_json(out / "storage_receipt.json", {
            "status": "FULL_ORIGINAL_TREES_MATERIALIZED", "methods": materialized,
            "preflight_sha256": sha(out / "storage_plan.json"), "journal_sha256": sha(out / "storage_journal.jsonl"),
            "free_bytes_after": shutil.disk_usage(out).free, "original_files_modified": False,
            "omitted_original_files": 0, "all_original_receipt_bytes_preserved": True,
        })
        for key, source in roots.items():
            need(tree_snapshot(source) == snapshots[key], "An original input changed during output")
        need(shutil.disk_usage(out).free >= reserve, "Final storage reserve was not retained")
        checked_file(pins, args.pins_sha256)
        controls(repo, plan)
        own_files = all_regular_files(out) - {"intake_receipt.json"}
        own_files = {n for n in own_files if not n.startswith("provenance/") and not n.startswith("payload/")}
        receipt.update(
            status=INTAKE_STATUS, pairs=len(result["modules"]),
            reused_existing_pair_count=plan["common_parent"]["pairs"],
            accepted_target_count=len(result["modules"]) - plan["common_parent"]["pairs"],
            modules_sha256=sha(out / "modules.json"), base_forest_intake=plan["common_parent"],
            composition_profile_sha256=PROFILE_BINDING["sha256"], ancestry=result["scope"]["ancestry"],
            direct_input_validation_calls=len(plan["cohorts"]) + 1,
            original_fifth_native_input=result["scope"]["original_fifth_native_input"],
            only_appended_module=result["scope"]["appended_records"][0],
            unchanged_original_validator_sha256=PRIOR_BINDING["sha256"], native_edge_above625=False,
            metadata_git_validation_performed=True, all_original_chains_preserved=True,
            original_entries_unchanged=True, new_mathematical_results_in_this_intake=0,
            own_file_bindings={n: {"bytes": file_at(out, n).stat().st_size, "sha256": sha(file_at(out, n))}
                               for n in sorted(own_files)})
        # All original validators already ran above. Exact source/clone snapshots
        # and original pins are rechecked here; future declared gates call recovered afresh.
        # Keep the on-disk receipt unfinished until every final check returns.
        verify_output(out, plan, result, snapshots, receipt)
        write_json(receipt_path, receipt, replace=True)
    except BaseException as error:
        receipt.update(status="failed", error=repr(error), traceback=traceback.format_exc())
        write_json(receipt_path, receipt, replace=True)
        raise
    finally:
        print(json.dumps({"status": receipt["status"], "receipt": str(receipt_path),
                          "pairs": receipt.get("pairs")}, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
