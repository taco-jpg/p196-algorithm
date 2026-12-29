#!/usr/bin/env python3
"""Fixed Upper and Seventh siblings over the same admitted Sixth625 input.

Both original native contexts and their complete records are preserved. Original
625 recovery remains complete; exact same-process625 reuse only avoids repeated
validation of an identical clone. Two original626 branches are validated before
one fixed627 composition. No compiler, checker, proof replay, synthetic master,
source-context rebasing or new serial native-proof edge is introduced.
"""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, json, os, re, resource, shutil, signal, stat, sys, traceback
sys.dont_write_bytecode = True
SELF_PATH ="research/ci/e8_upper_seventh_common625_intake01_v1/intake_upper_seventh_common625_v1.py"
PARENT_LOGICAL_PATH = "research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"
INTAKE_STATUS ="EXACT_UPPER_SEVENTH_COMMON627_FIXED_SIBLINGS_RESTORED_NO_PROOF_EXECUTION"
RECEIPT_SCHEMA ="e8-fixed-upper-seventh-common627-receipt-v1"
MAX_CHAIN_DEPTH = 64
PRIOR_FILENAME ="intake_after_scalar_moving622_sixth625_reuse.py"
PRIOR_BINDING ={
  "git_blob": "87822717149ee214ce998ba7cdb0369355c1352f",
  "sha256": "0f671fbd6118a08b1c7063a9d3c7e1883df3df81e12cc16a762b62fd559d3aa6",
  "bytes": 101278
}
HISTORY_BINDINGS ={
  "intake_after_scalar_moving622_c6b42d5_history.py": {
    "git_blob": "c6b42d5dfd25c7e5918db7cbe5920ff422b264eb",
    "sha256": "e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858",
    "bytes": 90387
  },
  "intake_after_scalar_moving622_c458_history.py": {
    "git_blob": "c45838dcea434ff52728e78acfd5a5039999550d",
    "sha256": "54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26",
    "bytes": 78898
  },
  "intake_after_scalar_moving622_279f_history.py": {
    "git_blob": "279f66538bac846a5d49278ae81989fc8f0a1c80",
    "sha256": "20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8",
    "bytes": 95776
  }
}
PROFILE_BINDING ={
  "path": "research/ci/e8_upper_seventh_common625_intake01_v1/references/composition_profile.json",
  "sha256": "ff0997ea69f7d116811e6df307263fb7038842b5b81363b8a911596e7c5caad6",
  "bytes": 33708
}
PLAN_FIXED ={
  "schema": "e8-fixed-upper-seventh-common627-intake-plan-v1",
  "status": "EXACT_ACCEPTED_SIBLINGS_BOUND_PENDING_COMPOSITION",
  "execution_mode": "metadata_only",
  "intake_path": "research/ci/e8_upper_seventh_common625_intake01_v1/intake_upper_seventh_common625_v1.py",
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
      "id": "upper",
      "validation_plan": {
        "git_blob": "8b3f93f9d60154a36b34288ecead41830f2c18cf",
        "sha256": "8c0e1508fb8f7cc581ed0eff27aa369890238a9d0a109d5d2b629e043000cd05",
        "bytes": 3665
      },
      "original_native_input": {
        "pairs": 625,
        "source_plan_sha256": "e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc",
        "intake_receipt_sha256": "288f8466f079aab4f812508a0804dec2bfac6c77c40d80a699c38e7ebfc769ff",
        "modules_sha256": "82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f"
      },
      "target_order": [
        "P196.NeutralNineCap.EightBulkUpperTailTenRefinement"
      ]
    },
    {
      "id": "seventh",
      "validation_plan": {
        "git_blob": "5ca5da8e717249504cd472eb011f983524443f13",
        "sha256": "205d4c087cfe3700bd60e4ee27fad4823dc351704459128997f9843a841224ab",
        "bytes": 3673
      },
      "original_native_input": {
        "pairs": 625,
        "source_plan_sha256": "e25390cad5ff47af8b103e1b6cec7c4fe2ba94a7d286b717cbb79bb64e910bdc",
        "intake_receipt_sha256": "288f8466f079aab4f812508a0804dec2bfac6c77c40d80a699c38e7ebfc769ff",
        "modules_sha256": "82a575fce824a7e407d4755fc7e6094c60a23025587d47bbabc252ee80e86d6f"
      },
      "target_order": [
        "P196.NeutralNineCap.EightBulkPhaseNineSeventhProfile"
      ]
    }
  ],
  "composition_profile": {
    "path": "research/ci/e8_upper_seventh_common625_intake01_v1/references/composition_profile.json",
    "sha256": "ff0997ea69f7d116811e6df307263fb7038842b5b81363b8a911596e7c5caad6",
    "bytes": 33708
  },
  "required_evidence": {
    "path": "research/ci/e8_upper_seventh_common625_intake01_v1/references/required105.json",
    "sha256": "9b0ce0446fc779cd182e57803767724c1d6ad1b48f9f41f63b6628a82f89059a",
    "bytes": 160955
  },
  "parent_acceptance": {
    "path": "research/ci/e8_upper_seventh_common625_intake01_v1/references/accepted_sixth625.json",
    "sha256": "8ea3826eaf02d705f8e88f9b29e7c35293c7a549404c865291ad3bcafbb3ac06",
    "bytes": 11741
  },
  "upper_acceptance": {
    "path": "research/ci/e8_upper_seventh_common625_intake01_v1/references/accepted_upper.json",
    "sha256": "dae19b4939f479a44e1fb82d2963f0030c038b658989b5200ebc74255371537b",
    "bytes": 9868
  },
  "seventh_acceptance": {
    "path": "research/ci/e8_upper_seventh_common625_intake01_v1/references/accepted_seventh.json",
    "sha256": "929d2aee405ccc0c240168207be7db68477b4acf10f4ec5eb3ba05e5f8869266",
    "bytes": 19898
  },
  "upper_validation_plan": {
    "path": "research/ci/e8_upper_seventh_common625_intake01_v1/UPPER_ORIGINAL_CONTEXT_PLAN.json",
    "sha256": "8c0e1508fb8f7cc581ed0eff27aa369890238a9d0a109d5d2b629e043000cd05",
    "bytes": 3665
  },
  "seventh_validation_plan": {
    "path": "research/ci/e8_upper_seventh_common625_intake01_v1/SEVENTH_ORIGINAL_CONTEXT_PLAN.json",
    "sha256": "205d4c087cfe3700bd60e4ee27fad4823dc351704459128997f9843a841224ab",
    "bytes": 3673
  }
}
REFERENCE_NAMES ={
  "composition_profile": "composition_profile.json",
  "required_evidence": "required105.json",
  "parent_acceptance": "accepted_sixth625.json",
  "upper_acceptance": "accepted_upper.json",
  "seventh_acceptance": "accepted_seventh.json",
  "upper_validation_plan": "UPPER_ORIGINAL_CONTEXT_PLAN.json",
  "seventh_validation_plan": "SEVENTH_ORIGINAL_CONTEXT_PLAN.json"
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
    """Load the exact625-only extension with all three unchanged adjacent histories."""
    base = Path(__file__).resolve().parent
    for name, pin in HISTORY_BINDINGS.items():
        checked_file(base / name, pin["sha256"], pin["bytes"])
    path = checked_file(base / PRIOR_FILENAME, PRIOR_BINDING["sha256"], PRIOR_BINDING["bytes"])
    spec = importlib.util.spec_from_file_location("fixed_upper_seventh_exact625_reuse", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    need(helper.MAX_CHAIN_DEPTH == MAX_CHAIN_DEPTH and
         helper.UTILITY_SHA == PLAN_FIXED["utility_sha256"] and
         helper.LEGACY_SHA == PLAN_FIXED["legacy_intake_sha256"] and
         helper.SELF_PATH == PARENT_LOGICAL_PATH and
         helper.PRIOR_SIXTH625_AFTER622_SHA == HISTORY_BINDINGS["intake_after_scalar_moving622_279f_history.py"]["sha256"] and
         helper.SIXTH625_PARENT_PLAN_SHA == PLAN_FIXED["common_parent"]["source_plan_sha256"],
         "Exact625 validator API identity changed")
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
    need(profile["schema"] == "p196.e8-fixed-upper-seventh-common625-profile.v1" and
         profile["status"] == "EXACT_ACCEPTED_SIBLINGS_BOUND_PENDING_627_COMPOSITION",
         "Wrong fixed two-sibling profile")
    need(profile["common_parent"] == plan["common_parent"] and
         set(profile["cohorts"]) == {"upper", "seventh"} and
         profile["cohort_order"] == ["upper", "seventh"] and
         all(value is None for value in profile["actual_output"].values()),
         "Profile cannot supply an invented successful successor")
    references = {
        "required_evidence": profile["required105"],
        "parent_acceptance": profile["parent"]["admission"],
        "upper_acceptance": profile["cohorts"]["upper"]["admission"],
        "seventh_acceptance": profile["cohorts"]["seventh"]["admission"],
        "upper_validation_plan": profile["cohorts"]["upper"]["validation_plan"],
        "seventh_validation_plan": profile["cohorts"]["seventh"]["validation_plan"],
    }
    for key, source in references.items():
        need(plan[key]["sha256"] == source["sha256"] and plan[key]["bytes"] == source["bytes"],
             "Fixed reference identity changed: " + key)
    parent = docs["parent_acceptance"]
    need(parent["schema"] == "p196.e8.sixth-on-carry625-actual-input-root-admission.v1" and
         parent["status"] == "ACCEPTED_EXACT_ACTUAL625_INPUT_EXTENDING_ACTUAL_CARRY624_WITH_PREVIOUSLY_ACCEPTED_SIXTH03" and
         parent["actual_input"]["pairs"] == 625 and
         parent["actual_input"]["map"]["sha256"] == profile["parent"]["map"]["sha256"] and
         parent["actual_input"]["receipt"]["sha256"] == profile["parent"]["receipt"]["sha256"] and
         parent["actual_input"]["plan"]["sha256"] == profile["parent"]["plan"]["sha256"],
         "Exact accepted Sixth625 authority changed")
    upper, seventh = docs["upper_acceptance"], docs["seventh_acceptance"]
    u, s = profile["cohorts"]["upper"], profile["cohorts"]["seventh"]
    need(upper["schema"] == "P196_E8_UPPER_TAIL_TEN_NATIVE03_ROOT_ACCEPTANCE_V1" and
         upper["status"] == "ACCEPTED_LEAN_VERIFIED_CONDITIONAL_THEOREMS" and
         upper["module"] == u["module"] and upper["source"] == u["source"] and
         upper["object"] == u["object"] and upper["endpoints"] == u["endpoints"] and
         upper["new_kernel_modules"] == 1 and upper["new_kernel_endpoints"] == 2 and
         upper["verification"]["strict_exit"] == upper["verification"]["replay_exit"] ==
         upper["verification"]["imported_axiom_audit_exit"] == 0 and
         upper["verification"]["same_object"] is True and
         upper["actual_successor_map626"] is None,
         "Exact accepted Upper authority changed")
    need(seventh["schema"] == "p196.e8.seventh-native02-original-root-proof-acceptance.v1" and
         seventh["status"] == "ACCEPTED_ORIGINAL_STRICT_KERNEL_REPLAY_AND_IMPORTED_AXIOM_AUDIT" and
         seventh["compiled"] is True and seventh["new_accepted_modules"] == 1 and
         seventh["new_accepted_endpoints"] == 2 and seventh["new_accepted_runtime_maps"] == 0 and
         seventh["exact_tuple"]["module"] == s["module"] and
         seventh["exact_tuple"]["source"] == s["source"] and
         seventh["exact_tuple"]["object"] == s["object"] and
         seventh["exact_tuple"]["target"] == s["target_receipt"] and
         seventh["exact_tuple"]["master"] == s["master"] and
         seventh["exact_tuple"]["endpoints"] == s["endpoints"] and
         seventh["official_same_object_replay"] is True and
         seventh["imported_axiom_audit"] is True and
         seventh["runtime_successor_map"] is None,
         "Exact accepted Seventh authority changed")
    for cid in ("upper", "seventh"):
        fixed = profile["cohorts"][cid]
        current = docs[cid + "_validation_plan"]
        need(current["intake_sha256"] == PRIOR_BINDING["sha256"] and
             current["intake_path"] == PARENT_LOGICAL_PATH and
             current["transport_artifact"] == fixed["transport_artifact"],
             "Each child must retain its own original native context")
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


def recover_shared_sixth(prior, roots, parent_plan, child_plans, util, profile, snapshots, depth):
    """Freshly validate exact Sixth625 once; retain both complete sibling verifiers."""
    need(set(roots) == {"parent", "upper", "seventh"} and
         set(child_plans) == {"upper", "seventh"}, "Unexpected fixed sibling roots")
    parent_root = canonical_root(roots["parent"])
    original = profile["parent"]
    fixed_plan, fixed_map = fixed_root(parent_root, original)
    need(fixed_plan == parent_plan and len(fixed_map) == 625 and
         parent_plan["intake_path"] == prior.SELF_PATH and
         parent_plan["intake_sha256"] == prior.PRIOR_SIXTH625_AFTER622_SHA and
         sha(parent_root / "source_pins.json") == prior.SIXTH625_PARENT_PLAN_SHA,
         "Only exact admitted Sixth625 permits local sharing")
    helper = prior.sibling_storage_helper()
    before = helper.tree_snapshot(parent_root)
    prior._progress("fixed_upper_seventh627_before_shared_sixth625_recovery")
    context = prior._validated_parent_context(parent_root, parent_plan, util, depth, before)
    need(context is not None, "Exact Sixth625 full recovery did not produce a context")
    baseline = context["result"]
    need(set(baseline) == {"modules", "payload", "receipt", "receipt_path", "master",
                          "forest_ancestry", "original_cohort_receipts"} and
         baseline["modules"] == fixed_map,
         "Unexpected Sixth625 returned metadata or paths")
    need(context["marker"] is prior._PARENT_REUSE_MARKER and
         context["depth"] == depth and context["result"] is baseline and
         context["parent_profile"]["source_plan_sha256"] == prior.SIXTH625_PARENT_PLAN_SHA,
         "Fresh same-process Sixth625 context identity changed")
    metadata = {key: value for key, value in baseline.items()
                if key not in ("payload", "receipt_path")}
    metadata_json = json.dumps(metadata, sort_keys=True, allow_nan=False)
    children = {}
    for cid in ("upper", "seventh"):
        clone = canonical_root(roots[cid] / "parent_intake")
        clone_plan, clone_map = fixed_root(clone, original)
        need(clone_plan == parent_plan and clone_map == fixed_map and
             subtree_snapshot(snapshots[cid], "parent_intake") == snapshots["parent"],
             "Every original common625 file and directory must match")
        relocated = prior.parse(metadata_json)
        relocated["payload"] = clone / "payload"
        relocated["receipt_path"] = clone / "intake_receipt.json"
        restored = dict(relocated)
        restored["payload"] = parent_root / "payload"
        restored["receipt_path"] = parent_root / "intake_receipt.json"
        need(prior._parent_result_identity(restored) == context["result_identity"],
             "Sixth625 relocation changed metadata beyond two returned paths")
        relocated_profile = prior._parent_reuse_profile(clone, clone_plan, relocated, depth)
        need(relocated_profile is not None and relocated_profile == context["parent_profile"],
             "Relocated Sixth625 original profile differs")
        current_context = dict(context)
        current_context.update(root=str(clone), result=relocated,
                               result_identity=prior._parent_result_identity(relocated),
                               parent_profile=relocated_profile)
        prior._progress("fixed_upper_seventh627_before_original_" + cid + "_verification")
        children[cid] = prior.verify_result(
            roots[cid], child_plans[cid], util, depth,
            read_json(roots[cid] / "intake_receipt.json"), validated_parent=current_context)
        prior._progress("fixed_upper_seventh627_after_original_" + cid + "_verification")
        need(prior._parent_result_identity(relocated) == current_context["result_identity"] and
             prior._parent_result_identity(baseline) == context["result_identity"],
             "A validated parent result changed during sibling verification")
    need(helper.tree_snapshot(parent_root) == before,
         "Common parent changed during complete sibling validation")
    return baseline, children


def validate_inputs(roots, plan, util, docs, snapshots, depth=0):
    need(type(depth) is int and 0 <= depth <= MAX_CHAIN_DEPTH - 21,
         "Explicit finite fixed-sibling composition depth")
    need(set(roots) == set(snapshots) == {"parent", "upper", "seventh"},
         "Exactly one common parent and two original sibling branches are required")
    prior = controls(Path.cwd().resolve(), plan)
    profile, required = docs["composition_profile"], docs["required_evidence"]
    for key, root in roots.items():
        need(tree_snapshot(root) == snapshots[key], "Pre-validation snapshot mismatch: " + key)
    parent_plan, parent_map = fixed_root(roots["parent"], profile["parent"])
    need(profile["common_parent"] == plan["common_parent"] and len(parent_map) == 625,
         "Fixed common parent scope changed")
    child_plans = {}
    for cid in ("upper", "seventh"):
        fixed = profile["cohorts"][cid]
        current = read_json(roots[cid] / "source_pins.json")
        checked_file(roots[cid] / "source_pins.json",
                     fixed["validation_plan"]["sha256"], fixed["validation_plan"]["bytes"])
        need(current == docs[cid + "_validation_plan"], "Unexpected original validation plan")
        child_plans[cid] = current
    parent, children = recover_shared_sixth(
        prior, roots, parent_plan, child_plans, util, profile, snapshots, depth + 1)
    need(parent["modules"] == parent_map and
         parent["receipt"]["ancestry"] == parent["forest_ancestry"] == profile["parent_ancestry"],
         "Actual Sixth625 recovery or original ancestry changed")
    common_contract = plan["common_parent"]
    modules = dict(parent_map)
    owners = {name: ("parent", record) for name, record in parent_map.items()}
    membership = {name: {"kind": "UNCHANGED_COMMON625_RECORD", "complete_record_unchanged": True}
                  for name in parent_map}
    cohorts = {"parent": {"relative_root": "provenance/common_parent",
                           "intake": common_contract, "admission": profile["parent"]["admission"],
                           "records_preserved": 625}}
    original_identities, child_ancestries = set(), {}
    for cid in ("upper", "seventh"):
        fixed, child = profile["cohorts"][cid], children[cid]
        name = fixed["module"]
        artifact = child_plans[cid]["transport_artifact"]
        need(name not in parent_map and name not in modules and
             set(child["modules"]) == set(parent_map) | {name} and len(child["modules"]) == 626,
             "Each original branch must contribute exactly its admitted single target")
        for old_name, record in parent_map.items():
            need(child["modules"][old_name] == record,
                 "An original full common625 record changed: " + old_name)
        selected = child["modules"][name]
        need(selected == fixed["expected_complete_original_record"],
             "Original source/object/provenance record changed")
        basis = roots[cid] / "proof_basis"
        for filename, key in (("execution.json", "master"), ("source_pins.json", "source_plan"),
                              ("target-0.json", "target_receipt")):
            pin = fixed[key]
            checked_file(basis / filename, pin["sha256"], pin["bytes"])
        master, source_plan = read_json(basis / "execution.json"), read_json(basis / "source_pins.json")
        target = read_json(basis / "target-0.json")
        need(master == child["master"] and master["native_input_contract"] ==
             source_plan["native_input"] == common_contract,
             "Every native proof must retain the exact common625 input contract")
        need(master["verified_import_bindings"] == parent_map and
             master["native_context"] == fixed["original_native_context"] and
             source_plan["modules"] == {name: fixed["original_source_binding"]},
             "Complete original source context or proof bindings changed")
        need(master["status"] == master["proof_gate_status"] == "passed" and
             master["completed_targets"] == source_plan["target_order"] == [name] and
             list(master["targets"]) == [name] and master["targets"][name] == target and
             master["existing_pairs_compilation"] is False and master["existing_pairs_replay"] is False,
             "Original successful single-target proof status changed")
        need(source_plan["runtime"] == parent_plan["runtime"] == plan["runtime"] and
             source_plan["limits"] == parent_plan["limits"] == plan["limits"] and
             master["compiler_sha256"] == plan["runtime"]["compiler_sha256"] and
             master["checker_sha256"] == plan["runtime"]["checker_sha256"],
             "Original runtime/compiler/checker or resource limits mismatch")
        need(artifact == fixed["transport_artifact"] and artifact["accepted_target_order"] == [name] and
             artifact["accepted_pair_count"] == 626 and artifact["baseline_pair_count"] == 625 and
             artifact["baseline_modules_sha256"] == common_contract["modules_sha256"] and
             artifact["baseline_intake_receipt_sha256"] == common_contract["intake_receipt_sha256"] and
             artifact["baseline_source_plan_sha256"] == common_contract["source_plan_sha256"],
             "Original native transport or common-parent identity changed")
        for category, value in (("run", master["native_run_id"]),
                                ("master", fixed["master"]["sha256"]),
                                ("source_commit", master["source_commit"]),
                                ("source_tree", master["source_tree"]),
                                ("context", artifact["native_context_sha256"]),
                                ("source_plan", fixed["source_plan"]["sha256"]),
                                ("transport", artifact["sha256"])):
            need((category, value) not in original_identities, "Same native sibling supplied twice")
            original_identities.add((category, value))
        order = dependency_order(selected["imports"], parent_map)
        need(order == profile["derived_required_order"] and len(order) == required["count"] == 105 and
             set(order) == set(required["records"]), "Exact common105 import closure changed")
        for dep in order:
            need(required["records"][dep] == parent_map[dep] == child["modules"][dep],
                 "Complete accepted prerequisite record changed: " + dep)
        need(all(dep in parent_map for dep in selected["imports"] if dep.startswith("P196.")),
             "A sibling cannot depend on the other new target")
        source = file_at(child["payload"], selected["source"])
        checked_file(source, fixed["source"]["sha256"], fixed["source"]["bytes"])
        obj = file_at(child["payload"], selected["object"])
        checked_file(obj, fixed["object"]["sha256"], fixed["object"]["bytes"])
        text = source.read_text(encoding="utf-8")
        for public in fixed["public_types"]:
            need(public["header"] in text, "Admitted complete public type changed")
        need(selected["endpoints"] == fixed["endpoints"] and len(selected["endpoints"]) == 2 and
             target["status"] == "passed" and target["axioms"] ==
             {endpoint: ["propext", "Classical.choice", "Quot.sound"] for endpoint in fixed["endpoints"]},
             "Original endpoint or imported axiom scope changed")
        receipt = child["receipt"]
        need(receipt["schema"] == prior.RECEIPT_SCHEMA and receipt["status"] == prior.INTAKE_STATUS and
             receipt["pairs"] == 626 and receipt["accepted_target_count"] == 1 and
             receipt["reused_existing_pair_count"] == 625 and
             receipt["compilers_invoked"] == receipt["checkers_invoked"] == receipt["graph_queries_invoked"] == 0 and
             receipt["parent_intake_receipt_sha256"] == common_contract["intake_receipt_sha256"] and
             receipt["ancestry"] == child["forest_ancestry"] == profile["child_ancestry"],
             "Fresh original-context validation receipt changed")
        child_ancestries[cid] = child["forest_ancestry"]
        modules[name] = selected
        owners[name] = (cid, selected)
        membership[name] = {"kind": "UNCHANGED_ORIGINAL_PASSED_NATIVE_TARGET", "owner": cid,
                            "complete_record_unchanged": True,
                            "original_native_input": common_contract,
                            "original_target_receipt": fixed["target_receipt"],
                            "original_master": fixed["master"],
                            "original_source_commit": master["source_commit"]}
        cohorts[cid] = {"relative_root": "provenance/cohorts/" + cid,
                        "validation_source_plan": fixed["validation_plan"],
                        "validation_receipt_sha256": sha(child["receipt_path"]),
                        "validation_modules_sha256": sha(roots[cid] / "modules.json"),
                        "validation_pairs": 626, "original_native_input": common_contract,
                        "original_master": fixed["master"], "original_target_receipt": fixed["target_receipt"],
                        "accepted_source": fixed["source"], "accepted_object": fixed["object"],
                        "admission": fixed["admission"], "only_contributed_module": name,
                        "original_context_relabelled": False}
    names = [profile["cohorts"][cid]["module"] for cid in ("upper", "seventh")]
    need(len(modules) == 627 and set(modules) - set(parent_map) == set(names) and
         all(modules[name] == record for name, record in parent_map.items()),
         "Output must preserve all625 records and add exactly two admitted original records")
    for name, record in modules.items():
        need(all(dep in modules for dep in record["imports"] if dep.startswith("P196.")),
             "Output import graph is not closed: " + name)
    ancestry = {"kind": "FIXED_UPPER_SEVENTH_SIBLINGS_OVER_ACTUAL_SIXTH625",
                "common_parent": common_contract, "parent_ancestry": parent["forest_ancestry"],
                "original_sibling_ancestries": child_ancestries,
                "maximum_input_ancestry_depth": 20, "composition_layers": 1,
                "maximum_effective_ancestry_depth": 21,
                "native_serial_edges_added_by_composition": 0,
                "either_sibling_rebased_on_other": False}
    scope = {"pairs": 627, "reused_existing_pairs": 625, "appended_records": names,
             "original_native_input": common_contract, "required_original_imports": profile["derived_required_order"],
             "logical_prerequisites_after_composition": 107,
             "original_accepted_endpoint_count": 4, "distinct_original_source_freezes": 2,
             "all625_parent_records_preserved": True, "all_original_bytes_retained": True,
             "new_mathematical_results_in_this_intake": 0, "compilers_invoked": 0,
             "checkers_invoked": 0, "graph_queries_invoked": 0, "ancestry": ancestry}
    for key, root in roots.items():
        need(tree_snapshot(root) == snapshots[key], "Input changed during complete original validation: " + key)
    return {"modules": modules, "owners": owners, "membership": membership, "cohorts": cohorts, "scope": scope}

def verify_output(directory, plan, result, snapshots, receipt):
    directory = canonical_root(directory)
    need(receipt["schema"] == RECEIPT_SCHEMA and receipt["status"] == INTAKE_STATUS,
         "No completed fixed Upper-Seventh627 metadata receipt")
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
         receipt["new_mathematical_results_in_this_intake"] == 0, "Improper Upper-Seventh627 composition description")
    need(receipt["pairs"] == len(result["modules"]) and
         receipt["reused_existing_pair_count"] == plan["common_parent"]["pairs"] and
         receipt["accepted_target_count"] == len(result["modules"]) - plan["common_parent"]["pairs"],
         "Actual derived module counts differ")
    need(receipt["modules_sha256"] == sha(directory / "modules.json"), "Combined map hash differs")
    for key, filename in OUTPUT_JSON.items():
        need(read_json(directory / filename) == result[key], "Derived original-evidence view differs: " + key)
    need(receipt["original_native_input"] == result["scope"]["original_native_input"] and
         receipt["appended_modules"] == result["scope"]["appended_records"] and
         receipt["exact625_reuse_validator_sha256"] == PRIOR_BINDING["sha256"] and
         receipt["unchanged_original279f_sha256"] ==
         HISTORY_BINDINGS["intake_after_scalar_moving622_279f_history.py"]["sha256"] and
         receipt["native_serial_edges_added_by_composition"] == 0,
         "Fixed original-context sibling receipt changed")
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
    need(set(roots) == set(snapshots) == {"parent", "upper", "seventh"} and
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
        "schema": "e8-fixed-upper-seventh627-validation-phase-inputs-v1",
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
             pair[0] in ("parent", "upper", "seventh") and isinstance(pair[1], dict) and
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
            packet = {"schema": "e8-fixed-upper-seventh627-validation-phase-result-v1",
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
             packet["schema"] == "e8-fixed-upper-seventh627-validation-phase-result-v1" and
             packet["status"] == "PASS_METADATA_VALIDATION" and packet["nonce"] == nonce and
             packet["binding_sha256"] == binding,
             "Stale or substituted metadata validation child result")
        need(validation_phase_identity(
            roots, plan, util, docs, snapshots, pins, pins_sha256,
            reference_paths, depth) == binding, "Creator inputs changed during validation")
        result = validation_phase_result(packet["result"])
        print(json.dumps({"schema": "e8-fixed-upper-seventh627-validation-phase-receipt-v1",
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
            original_native_input=result["scope"]["original_native_input"],
            appended_modules=result["scope"]["appended_records"],
            exact625_reuse_validator_sha256=PRIOR_BINDING["sha256"],
            unchanged_original279f_sha256=HISTORY_BINDINGS["intake_after_scalar_moving622_279f_history.py"]["sha256"],
            native_serial_edges_added_by_composition=0,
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
