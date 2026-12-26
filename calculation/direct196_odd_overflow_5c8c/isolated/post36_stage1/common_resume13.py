#!/usr/bin/env python3
"""Exact source and original-object controls for the first post36 continuation."""
import contextlib, hashlib, importlib.util, json, os, re, shutil, subprocess, sys
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post36_stage1"
OLD_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/post17"
OLD_POLICY = OLD_CONTROL + "/policy.json"
OLD_POLICY_SHA = "9bf38d3cc4716f396a186012be8bc1677309253b4d067b983ed3fdcfa19a7f6c"
OLD_PREPARE = OLD_CONTROL + "/prepare.py"
OLD_PREPARE_SHA = "a19f464784eef476a7bcf11e2d638328b4beec75015122d6b0469b6894a3e41e"
OLD_RESUME = OLD_CONTROL + "/resume_thirty_three.py"
OLD_RESUME_SHA = "4ce1243b2209c7581daf4134d4821419462436e13ad645700e96a0cbe638fb58"
READER = "calculation/x07_adaptive_collision/restore_accepted_objects.py"
READER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
PACKAGES = "calculation/direct196_odd_overflow_5c8c/isolated/ten_layer/accepted_packages.py"
PACKAGES_SHA = "600af0399636791a3e92071b005ae7445a9becd0106ae7e1becd76dc660f1bf6"
LIMITS = {"threads":1,"cpu_affinity_count":1,"address_space_bytes":8589934592,
          "proof_action_cpu_seconds":1200,"proof_action_wall_seconds":1200,
          "workflow_timeout_minutes":40}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1048576), b""):
            h.update(block)
    return h.hexdigest()

def jread(path):
    return json.loads(path.read_bytes())

def atomic(path, value):
    temp = path.with_name(path.name + ".tmp")
    need(not temp.exists() and not temp.is_symlink(), "fresh temporary receipt")
    temp.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temp.replace(path)

def pinned(root, path, wanted):
    p = root / path
    need(p.is_file() and not p.is_symlink() and digest(p) == wanted,
         "exact pinned file: " + path)
    return p

def load(root, path, wanted, label):
    p = pinned(root, path, wanted)
    spec = importlib.util.spec_from_file_location(label, p)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def copy_exact(source, dest, wanted):
    need(source.is_file() and not source.is_symlink() and digest(source) == wanted,
         "authenticated original or selected source bytes")
    need(not dest.exists() and not dest.is_symlink(), "exclusive input copy")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as incoming, dest.open("xb") as outgoing:
        shutil.copyfileobj(incoming, outgoing, length=1048576)
    need(digest(dest) == wanted, "copied bytes unchanged")
    dest.chmod(0o444)

def old_policy(root):
    return jread(pinned(root, OLD_POLICY, OLD_POLICY_SHA))

@contextlib.contextmanager
def original_policy_environment():
    current = os.environ["PINS_SHA256"]
    os.environ["PINS_SHA256"] = OLD_POLICY_SHA
    try:
        yield
    finally:
        os.environ["PINS_SHA256"] = current

def original_inputs(root, out, policy):
    old = old_policy(root)
    need(policy["legacy_policy"] == {"path":OLD_POLICY, "sha256":OLD_POLICY_SHA},
         "exact unchanged original policy binding")
    prior = load(root, OLD_PREPARE, OLD_PREPARE_SHA, "unchanged_post17_input_validator")
    with original_policy_environment():
        accepted, counts = prior.validate_prepared_inputs(root, out / "original_post17", old)
    need(len(accepted) == 314 and all(not b["new_compilation"] and not b["new_replay"]
                                    for b in accepted.values()), "314 original input records")
    return old, accepted, counts

def scope(policy):
    order, targets = policy["target_order"], policy["targets"]
    need(len(order) == len(set(order)) == len(targets) == 38 and set(order) == set(targets),
         "exact 38 fresh target names")
    need(policy["new_mathematical_modules"] == order and
         policy["cumulative_successor_modules"] == [] and
         policy["context_revalidation_modules"] == [], "only 38 new mathematical module names")
    endpoints = [e for n in order for e in targets[n]["endpoints"]]
    need(len(endpoints) == len(set(endpoints)) == 92 and
         all(targets[n]["new_endpoints"] == targets[n]["endpoints"] and
             targets[n]["retained_endpoints"] == [] and
             targets[n]["verification_role"] == "new_mathematical_target" for n in order),
         "exact 92 nonempty fresh complete assertions")
    groups = policy["input_modules"]
    need(set(groups) == {"original314","completed36","fullhigh"} and
         [len(groups[k]) for k in ("original314","completed36","fullhigh")] == [311,11,1],
         "exact 311 plus 11 plus 1 original inputs")
    inputs = [n for g in groups.values() for n in g]
    need(len(inputs) == len(set(inputs)) == 323 and not set(inputs).intersection(order),
         "disjoint 323 original inputs and 38 fresh targets")
    need(policy["scope"] == {"accepted_inputs":323,"target_modules":38,
         "closure_modules":361,"new_mathematical_modules":38,"new_mathematical_endpoints":92,
         "context_revalidation_modules":0,"context_revalidation_endpoints":0,
         "expected_full_type_audits":38,"expected_nonempty_full_type_audits":38,
         "zero_endpoint_support_import_audits":0}, "fixed first-stage mathematical scope")
    need(policy["limits"] == LIMITS, "unchanged action and workflow limits")

def verify(root, out, policy_path, policy):
    scope(policy)
    need(out.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()) and
         not out.is_relative_to(root) and not out.is_symlink(), "isolated stage root")
    need(os.environ["GITHUB_REPOSITORY"] == policy["repository"] ==
         "taco-jpg/p196-algorithm" and
         os.environ["GITHUB_REF_NAME"] == policy["branch"] ==
         "ci/direct196-forkone-private-5288d7-5c8c105226cc" and
         os.environ["GITHUB_RUN_ATTEMPT"] == "1", "exact reserved temporary native workflow")
    need(digest(policy_path) == os.environ["PINS_SHA256"], "frozen current policy")
    need(subprocess.check_output(["git","rev-parse","HEAD"], text=True).strip() ==
         os.environ["GITHUB_SHA"], "actual current checkout")
    old = old_policy(root)
    need(policy["runtime"] == old["runtime"] and policy["limits"] == old["limits"] and
         policy["utility_path"] == old["utility_path"] and
         policy["utility_sha256"] == old["utility_sha256"] and
         policy["legacy_history_zip_sha256"] == old["original"]["zip_sha256"],
         "original runtime and action utility")
    need(all(policy["program_sha256"].get(p) == h for p,h in old["program_sha256"].items()) and
         policy["protected_sha256"] == old["original"]["protected_sha256"],
         "all 84 original program pins and protected inputs unchanged")
    for p,h in dict(policy["program_sha256"], **policy["protected_sha256"]).items():
        pinned(root,p,h)
    for b in policy["targets"].values():
        pinned(root,b["source_file"],b["source_sha256"])
        pinned(root,b["audit_file"],b["audit_sha256"])
    need(not (root/"lean/lakefile.lean").exists() and
         not (root/"lean/.lake/kernel-replay-ok.json").exists() and
         not (root/"lean/.lake/build/lib/lean/P196").exists(),
         "no canonical build or replay state")
    return old
