#!/usr/bin/env python3
"""Twelve owned runtime-boundary fixtures. No network, native command or actual authority."""
import copy
import datetime as dt
import io
import json
from pathlib import Path
import tempfile
import unittest
import zipfile
import integration_controller as C

def pin_fixture():
    return C.pin(b"owned fixture only\n")

def authority_fixture():
    return {"enabled": True, "scope": "post14d-map-integration-and-fresh-custody",
            "nonce": "a"*40, "issued_at": "2026-01-01T00:00:00Z", "expires_at": "2026-01-01T02:00:00Z",
            "activation_limit": 1, "event_name": "push", "controller_ref": "refs/heads/main",
            "main_before": {"commit": "1"*40, "tree": "2"*40},
            "owner_agent_id": 999999, "ownership_at_issue": {
                "agent_id": 999999, "fences": {"assembly": 1, "transport": 1, "organization": 1},
                "receipt": pin_fixture()},
            "target": {"commit": C.HEAD, "tree": C.TREE}, "original_artifact_requests": 0,
            "original_log_requests": 0, "native_commands": 0,
            "custody_ref": C.SPEC["publication_scope"]["prefix"] + "a"*40, "custody_expected_old": None,
            "custody_push_limit": 1, "main_updates": 0, "validation_ref_updates": 0, "existing_ref_rewrites": 0,
            "publication_base": {"ref": "refs/heads/organization/physical-reorganization-validation", "commit": C.HEAD, "tree": C.TREE}}

def event_fixture():
    c = {"schema": C.SCHEMA + ".Root-controls", "status": "GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW",
         "repository": C.SPEC["repository"], "specification": C.SPEC_PIN,
         "target": {"commit": C.HEAD, "tree": C.TREE}, "mode": "fixed-map-and-two-gates",
         "full_generation": False, "later_intake_included": False, "native_commands": 0,
         "member_inventory": C.SPEC["member_inventory"], "authority": authority_fixture()}
    for key in ("controller_source", "root_source_review", "independent_source_review", "root_input_review"):
        c[key] = pin_fixture()
    c.update(copy.deepcopy(C.SPEC["accepted_inputs"]))
    env = {"GITHUB_REPOSITORY": C.SPEC["repository"], "GITHUB_REPOSITORY_ID": str(C.SPEC["repository_id"]),
           "GITHUB_ACTOR_ID": str(C.SPEC["actor_id"]), "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
           "GITHUB_REF": "refs/heads/main", "GITHUB_SHA": "3"*40, "GITHUB_WORKFLOW_SHA": "3"*40,
           "GITHUB_WORKFLOW_REF": C.SPEC["repository"] + "/" + C.SPEC["workflow_path"] + "@refs/heads/main",
           "GITHUB_RUN_ID": "123"}
    payload = {"ref": "refs/heads/main", "before": "1"*40, "after": "3"*40, "created": False,
               "deleted": False, "forced": False, "head_commit": {"id": "3"*40},
               "repository": {"id": C.SPEC["repository_id"], "full_name": C.SPEC["repository"]},
               "sender": {"id": C.SPEC["actor_id"]}}
    return c, env, payload, C.utc("2026-01-01T01:00:00Z")

def phase_fixture(root, exit_code=0):
    label = "01-owned"
    for name, data in (("stdout", b"complete stdout\n"), ("stderr", b"complete stderr\n")):
        (root / (label + "." + name)).write_bytes(data)
    p = {"label": label, "exit_code": exit_code, "spawn_outcome": "PROCESS_RETURNED",
         "stream_complete": True, "overflow": False, "cleanup": {"complete": True, "survivors": [], "errors": []},
         "failure": None if exit_code == 0 else "PROCESS_NONZERO", "status": "PASS" if exit_code == 0 else "FAILED",
         "streams": {n: {"path": str(root / (label + "." + n)),
                         "identity": C.pin((root / (label + "." + n)).read_bytes())}
                     for n in ("stdout", "stderr")}}
    (root / (label + ".result.json")).write_bytes(C.encoded(p))
    return p, label

def member_fixture():
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_STORED) as z:
        z.writestr("ledger-repair-evidence/owned.json", b"{}\n")
    with zipfile.ZipFile(io.BytesIO(buf.getvalue()), "r") as z:
        i = z.infolist()[0]
    r = {"path": i.filename, "directory": False, "bytes": i.file_size,
         "compressed_bytes": i.compress_size, "CRC32": i.CRC, "flags": i.flag_bits,
         "header_offset": i.header_offset, "external_attr": i.external_attr,
         "complete_CRC_checked": True, "identity": C.pin(b"{}\n")}
    return i, r

class BoundaryCases(unittest.TestCase):
    def test01_exact_six_export_pins_required(self):
        value = {"export_outputs": copy.deepcopy(C.SPEC["export_outputs"]),
                 "actual_export_candidate": None, "execution_authority": None}
        self.assertEqual(C.export_pins(value), C.SPEC["export_outputs"])
        for name in value["export_outputs"]:
            bad = copy.deepcopy(value); bad["export_outputs"][name]["sha256"] = "0"*64
            with self.assertRaises(C.G.Refusal): C.export_pins(bad)
        bad = copy.deepcopy(value); del bad["export_outputs"]["manifest.before.json"]
        with self.assertRaises(C.G.Refusal): C.export_pins(bad)
        bad = copy.deepcopy(value); bad["actual_export_candidate"] = "4"*40
        with self.assertRaises(C.G.Refusal): C.export_pins(bad)

    def test02_unsafe_zip_names_refuse(self):
        self.assertEqual(C.zip_name("ledger-repair-evidence/export/manifest.after.json"),
                         "ledger-repair-evidence/export/manifest.after.json")
        for bad in ("../outside", "/ledger-repair-evidence/x", "ledger-repair-evidence/../x",
                    "ledger-repair-evidence/.git/config", "ledger-repair-evidence//x",
                    "other-root/x", "ledger-repair-evidence/back\\slash",
                    "ledger-repair-evidence/x\nbad"):
            with self.assertRaises(C.G.Refusal): C.zip_name(bad)

    def test03_zip_metadata_and_duplicate_names_refuse(self):
        i, r = member_fixture(); C.zip_metadata(i, r); C.member_domain([r], [i])
        for field, wrong in (("CRC32", r["CRC32"] ^ 1), ("bytes", r["bytes"]+1),
                             ("complete_CRC_checked", False), ("header_offset", r["header_offset"]+1)):
            bad = dict(r); bad[field] = wrong
            with self.assertRaises(C.G.Refusal): C.zip_metadata(i, bad)
        with self.assertRaises(C.G.Refusal): C.member_domain([r, r], [i, i])
        i.flag_bits |= 1
        with self.assertRaises(C.G.Refusal): C.zip_metadata(i, dict(r, flags=i.flag_bits))

    def test04_phase_exit_stream_and_cleanup_are_all_required(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d); p, label = phase_fixture(root)
            self.assertTrue(C.phase_custody(p, root, label))
            for edit in ("stream", "cleanup", "result"):
                q = copy.deepcopy(p)
                if edit == "stream": q["stream_complete"] = False
                if edit == "cleanup": q["cleanup"]["complete"] = False
                if edit == "result": q["status"] = "FAILED"
                with self.assertRaises(C.G.Refusal): C.phase_custody(q, root, label)
            (root / (label + ".stdout")).write_bytes(b"changed\n")
            with self.assertRaises(C.G.Refusal): C.phase_custody(p, root, label)

    def test05_complete_nonzero_gate_is_failure_not_custody_loss(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d); p, label = phase_fixture(root, 1)
            self.assertFalse(C.phase_custody(p, root, label))
            p["status"] = "PASS"
            with self.assertRaises(C.G.Refusal): C.phase_custody(p, root, label)

    def test06_single_manifest_delta_only(self):
        exact = b"M\0" + C.MANIFEST.encode() + b"\0"
        self.assertTrue(C.unchanged_single_path(exact))
        for bad in (b"", exact+b"A\0other\0", exact.replace(b"M", b"A", 1), b"M\0lean/file.lean\0"):
            with self.assertRaises(C.G.Refusal): C.unchanged_single_path(bad)
        body = b"tree " + b"4"*40 + b"\nparent " + b"5"*40 + b"\n\nowned\n"
        digest = C.hashlib.sha1(b"commit " + str(len(body)).encode() + b"\0" + body).hexdigest()
        self.assertTrue(C.verify_commit(body, digest, "4"*40, "5"*40))
        with self.assertRaises(C.G.Refusal): C.verify_commit(body, digest, "4"*40, "6"*40)

    def test07_current_baseline_commit_tree_required(self):
        base = C.SPEC["baseline"]
        self.assertTrue(C.verify_baseline(base["commit"], base["tree"], base))
        for commit, tree in ((C.HEAD, base["tree"]), (base["commit"], C.TREE), ("", base["tree"])):
            with self.assertRaises(C.G.Refusal): C.verify_baseline(commit, tree, base)

    def test08_map_blob_and_pack_caps_are_measured(self):
        self.assertTrue(C.measured_fit(79922751, 100000000, 50000000))
        for row in ((C.LIMITS["publication_blob_bytes"]+1, 100000000, 50000000),
                    (79922751, C.LIMITS["publication_new_bytes"]+1, 50000000),
                    (79922751, 100000000, C.LIMITS["pack_bytes"]+1), (79922751, 100000000, 0)):
            with self.assertRaises(C.G.Refusal): C.measured_fit(*row)

    def test09_expired_or_second_attempt_authority_refuses(self):
        c, env, event, now = event_fixture()
        self.assertEqual(C.current_scope(c, env, event, now)["run_id"], 123)
        with self.assertRaises(C.G.Refusal):
            C.current_scope(c, env, event, C.utc("2026-01-01T02:00:01Z"))
        wrong = dict(env, GITHUB_RUN_ATTEMPT="2")
        with self.assertRaises(C.G.Refusal): C.current_scope(c, wrong, event, now)
        wrong_event = dict(event, forced=True)
        with self.assertRaises(C.G.Refusal): C.current_scope(c, env, wrong_event, now)
        missing = copy.deepcopy(c); missing["authority"] = None
        with self.assertRaises(C.G.Refusal): C.current_scope(missing, env, event, now)

    def test10_publication_is_fresh_named_custody_only(self):
        a = authority_fixture(); self.assertEqual(C.publication_ref(a), a["custody_ref"])
        for k, v in (("custody_ref", "refs/heads/main"), ("custody_expected_old", "f"*40),
                     ("custody_push_limit", 2), ("main_updates", 1), ("existing_ref_rewrites", 1)):
            bad = dict(a); bad[k] = v
            with self.assertRaises(C.G.Refusal): C.publication_ref(bad)
        bad = copy.deepcopy(a); bad["publication_base"]["ref"] = "refs/heads/main"
        with self.assertRaises(C.G.Refusal): C.publication_ref(bad)
        bad = copy.deepcopy(a); bad["publication_base"]["commit"] = None
        with self.assertRaises(C.G.Refusal): C.publication_ref(bad)

    def test11_changed_input_pin_or_carrier_scope_refuses(self):
        c, env, event, now = event_fixture()
        bad = copy.deepcopy(c); bad["recovery_DATA_adoption"]["sha256"] = "f"*64
        with self.assertRaises(C.G.Refusal): C.current_scope(bad, env, event, now)
        manifest = {"schema": "p196-ledger-recovery-manifest-v1", "complete": True,
                    "source": {"run_id": C.SPEC["source_artifact"]["run_id"],
                               "head": C.SPEC["source_artifact"]["head"],
                               "artifact_id": C.SPEC["source_artifact"]["artifact_id"]}}
        self.assertTrue(C.carrier_scope(manifest))
        for key, value in (("run_id", 1), ("artifact_id", 1), ("head", "0"*40)):
            bad = copy.deepcopy(manifest); bad["source"][key] = value
            with self.assertRaises(C.G.Refusal): C.carrier_scope(bad)
        with self.assertRaises(C.G.Refusal): C.complete_pin({"bytes": 1, "git_blob": "a"*40})

    def test12_final_generation_and_native_credit_stay_unbound(self):
        r = {"native_commands": 0, "full_generation": None, "final_context_acceptance": None}
        self.assertTrue(C.exact_context_fields(r))
        for key, value in (("native_commands", 1), ("full_generation", "PASS"),
                           ("final_context_acceptance", True)):
            bad = dict(r); bad[key] = value
            with self.assertRaises(C.G.Refusal): C.exact_context_fields(bad)
        c, env, event, now = event_fixture()
        for key in ("full_generation", "later_intake_included"):
            bad = copy.deepcopy(c); bad[key] = True
            with self.assertRaises(C.G.Refusal): C.current_scope(bad, env, event, now)

if __name__ == "__main__":
    unittest.main(verbosity=2)
