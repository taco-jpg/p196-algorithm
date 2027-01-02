#!/usr/bin/env python3
"""Revalidate1307 retained compilations, freshly compile6461, replay all7768."""
from pathlib import Path
import argparse
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import signal
import sys
import time
import traceback

PACKAGE = Path(__file__).resolve().parent
BOOTSTRAP_PIN = {'bytes': 2337, 'sha256': '86bb5a0e8e5cb112e68ffcbff6711975b444097e411b449a19ba893becff9e91', 'git_blob': '5118665314bed07464103e1103c5a34a0ea2d4ac'}
CORE_PIN = {'bytes': 53082, 'sha256': '741b4a1be22350dac7601b2ec123342fbb108a2388d1b961311250dbd8188892', 'git_blob': '9d72344b8df5c1a0d895f68329b7a13197331c7b'}
EXPECTED_FILES = set(['antecedents/resume7768/Root-INPUT.json', 'antecedents/resume7768/antecedents/public-p196-clean7768/Root-INPUT.json', 'antecedents/resume7768/antecedents/public-p196-clean7768/clean_bootstrap.py', 'antecedents/resume7768/antecedents/public-p196-clean7768/clean_core.py', 'antecedents/resume7768/antecedents/public-p196-clean7768/clean_delivery.py', 'antecedents/resume7768/antecedents/public-p196-clean7768/clean_native.py', 'antecedents/resume7768/antecedents/public-p196-clean7768/configuration.json', 'antecedents/resume7768/antecedents/public-p196-clean7768/controls.json', 'antecedents/resume7768/antecedents/public-p196-clean7768/current-inventory.json', 'antecedents/resume7768/antecedents/public-p196-clean7768/queries.json', 'antecedents/resume7768/antecedents/public-p196-clean7768/test_clean.py', 'antecedents/resume7768/antecedents/public-p196-shared/control_manifest.json', 'antecedents/resume7768/antecedents/public-p196-shared/public_common.py', 'antecedents/resume7768/antecedents/public-p196-shared/public_full_verify.py', 'antecedents/resume7768/antecedents/public-p196-shared/public_input.json', 'antecedents/resume7768/antecedents/public-p196-shared/public_native_call.py', 'antecedents/resume7768/antecedents/public-p196-shared/public_products.py', 'antecedents/resume7768/antecedents/public-p196-shared/public_report.py', 'antecedents/resume7768/antecedents/public-p196-shared/public_schedule.py', 'antecedents/resume7768/antecedents/public-p196-shared/public_shared_delivery.py', 'antecedents/resume7768/antecedents/public-p196-shared/test_public_full.py', 'antecedents/resume7768/antecedents/public-p196-shared/test_public_schedule.py', 'antecedents/resume7768/configuration.json', 'antecedents/resume7768/controls.json', 'antecedents/resume7768/current-inventory.json', 'antecedents/resume7768/public_common.py', 'antecedents/resume7768/recover_common04.py', 'antecedents/resume7768/resume_bootstrap.py', 'antecedents/resume7768/resume_core.py', 'antecedents/resume7768/resume_delivery.py', 'antecedents/resume7768/resume_native.py', 'antecedents/resume7768/resume_transport.py', 'antecedents/resume7768/retained-selection.json', 'antecedents/resume7768/runtime/control_manifest.json', 'antecedents/resume7768/runtime/public_common.py', 'antecedents/resume7768/runtime/public_full_verify.py', 'antecedents/resume7768/runtime/public_input.json', 'antecedents/resume7768/runtime/public_native_call.py', 'antecedents/resume7768/runtime/public_products.py', 'antecedents/resume7768/runtime/public_report.py', 'antecedents/resume7768/runtime/public_schedule.py', 'antecedents/resume7768/runtime/public_shared_delivery.py', 'antecedents/resume7768/runtime/test_public_full.py', 'antecedents/resume7768/runtime/test_public_schedule.py', 'antecedents/resume7768/test_resume.py', 'authenticate.py', 'closed-products/MANIFEST.json', 'closed-products/antecedent-tests/MANIFEST.json', 'closed-products/antecedent-tests/recover_archive.py', 'closed-products/antecedent-tests/test_recovery.py', 'closed-products/common04/archive-parts/part-000.b64', 'closed-products/common04/archive-parts/part-001.b64', 'closed-products/common04/archive-parts/part-002.b64', 'closed-products/common04/archive-parts/part-003.b64', 'closed-products/common04/archive-parts/part-004.b64', 'closed-products/common04/archive-parts/part-005.b64', 'closed-products/common04/archive-parts/part-006.b64', 'closed-products/common04/archive-parts/part-007.b64', 'closed-products/common04/archive-parts/part-008.b64', 'closed-products/common04/archive-parts/part-009.b64', 'closed-products/common04/archive-parts/part-010.b64', 'closed-products/common04/archive-parts/part-011.b64', 'closed-products/common04/archive-parts/part-012.b64', 'closed-products/common04/archive-parts/part-013.b64', 'closed-products/common04/archive-parts/part-014.b64', 'closed-products/common04/archive-parts/part-015.b64', 'closed-products/common04/archive-parts/part-016.b64', 'closed-products/common04/archive-parts/part-017.b64', 'closed-products/common04/archive-parts/part-018.b64', 'closed-products/common04/archive-parts/part-019.b64', 'closed-products/common04/archive-parts/part-020.b64', 'closed-products/common04/archive-parts/part-021.b64', 'closed-products/common04/archive-parts/part-022.b64', 'closed-products/common04/archive-parts/part-023.b64', 'closed-products/common04/archive-parts/part-024.b64', 'closed-products/common04/archive-parts/part-025.b64', 'closed-products/common04/archive-parts/part-026.b64', 'closed-products/common04/archive-parts/part-027.b64', 'closed-products/common04/archive-parts/part-028.b64', 'closed-products/common04/archive-parts/part-029.b64', 'closed-products/common04/archive-parts/part-030.b64', 'closed-products/common04/archive-parts/part-031.b64', 'closed-products/common04/archive-parts/part-032.b64', 'closed-products/common04/archive-parts/part-033.b64', 'closed-products/common04/archive-parts/part-034.b64', 'closed-products/common04/archive-parts/part-035.b64', 'closed-products/common04/archive-parts/part-036.b64', 'closed-products/common04/archive-parts/part-037.b64', 'closed-products/common04/archive-parts/part-038.b64', 'closed-products/common04/archive-parts/part-039.b64', 'closed-products/common04/archive-parts/part-040.b64', 'closed-products/common04/archive-parts/part-041.b64', 'closed-products/common04/archive-parts/part-042.b64', 'closed-products/common04/archive-parts/part-043.b64', 'closed-products/common04/archive-parts/part-044.b64', 'closed-products/common04/archive-parts/part-045.b64', 'closed-products/common04/archive-parts/part-046.b64', 'closed-products/common04/archive-parts/part-047.b64', 'closed-products/common04/archive-parts/part-048.b64', 'closed-products/common04/archive-parts/part-049.b64', 'closed-products/common04/archive-parts/part-050.b64', 'closed-products/common04/archive-parts/part-051.b64', 'closed-products/common04/archive-parts/part-052.b64', 'closed-products/common04/archive-parts/part-053.b64', 'closed-products/common04/archive-parts/part-054.b64', 'closed-products/common05/archive-parts/part-000.b64', 'closed-products/common05/archive-parts/part-001.b64', 'closed-products/common05/archive-parts/part-002.b64', 'closed-products/common05/archive-parts/part-003.b64', 'closed-products/common05/archive-parts/part-004.b64', 'closed-products/common05/archive-parts/part-005.b64', 'closed-products/common05/archive-parts/part-006.b64', 'closed-products/common05/archive-parts/part-007.b64', 'closed-products/common05/archive-parts/part-008.b64', 'closed-products/common05/archive-parts/part-009.b64', 'closed-products/common05/archive-parts/part-010.b64', 'closed-products/common05/archive-parts/part-011.b64', 'closed-products/common05/archive-parts/part-012.b64', 'closed-products/common05/archive-parts/part-013.b64', 'closed-products/common05/archive-parts/part-014.b64', 'closed-products/common05/archive-parts/part-015.b64', 'closed-products/common05/archive-parts/part-016.b64', 'closed-products/common05/archive-parts/part-017.b64', 'closed-products/common05/archive-parts/part-018.b64', 'closed-products/common05/archive-parts/part-019.b64', 'closed-products/common05/archive-parts/part-020.b64', 'closed-products/common05/archive-parts/part-021.b64', 'closed-products/common05/archive-parts/part-022.b64', 'closed-products/common05/archive-parts/part-023.b64', 'closed-products/common05/archive-parts/part-024.b64', 'closed-products/common05/archive-parts/part-025.b64', 'closed-products/common05/archive-parts/part-026.b64', 'closed-products/common05/archive-parts/part-027.b64', 'closed-products/common05/archive-parts/part-028.b64', 'closed-products/common05/archive-parts/part-029.b64', 'closed-products/common05/archive-parts/part-030.b64', 'closed-products/common05/archive-parts/part-031.b64', 'closed-products/common05/archive-parts/part-032.b64', 'closed-products/common05/archive-parts/part-033.b64', 'closed-products/common05/archive-parts/part-034.b64', 'closed-products/common05/archive-parts/part-035.b64', 'closed-products/common05/archive-parts/part-036.b64', 'closed-products/common05/archive-parts/part-037.b64', 'closed-products/common05/archive-parts/part-038.b64', 'closed-products/common05/archive-parts/part-039.b64', 'closed-products/common05/archive-parts/part-040.b64', 'closed-products/common05/archive-parts/part-041.b64', 'closed-products/common05/archive-parts/part-042.b64', 'closed-products/common05/archive-parts/part-043.b64', 'closed-products/common05/archive-parts/part-044.b64', 'closed-products/common05/archive-parts/part-045.b64', 'closed-products/common05/archive-parts/part-046.b64', 'closed-products/common05/archive-parts/part-047.b64', 'closed-products/common05/archive-parts/part-048.b64', 'closed-products/common05/archive-parts/part-049.b64', 'closed-products/common05/archive-parts/part-050.b64', 'closed-products/common05/archive-parts/part-051.b64', 'closed-products/common05/archive-parts/part-052.b64', 'closed-products/common05/archive-parts/part-053.b64', 'closed-products/common05/archive-parts/part-054.b64', 'closed-products/common05/archive-parts/part-055.b64', 'closed-products/common05/archive-parts/part-056.b64', 'closed-products/common05/archive-parts/part-057.b64', 'closed-products/common05/archive-parts/part-058.b64', 'closed-products/common05/archive-parts/part-059.b64', 'closed-products/common05/archive-parts/part-060.b64', 'closed-products/common05/archive-parts/part-061.b64', 'closed-products/common05/archive-parts/part-062.b64', 'closed-products/common05/archive-parts/part-063.b64', 'closed-products/common05/archive-parts/part-064.b64', 'closed-products/common05/archive-parts/part-065.b64', 'closed-products/common05/archive-parts/part-066.b64', 'closed-products/common05/archive-parts/part-067.b64', 'closed-products/common05/archive-parts/part-068.b64', 'closed-products/common05/archive-parts/part-069.b64', 'closed-products/common05/archive-parts/part-070.b64', 'closed-products/common05/archive-parts/part-071.b64', 'closed-products/common05/archive-parts/part-072.b64', 'closed-products/common05/archive-parts/part-073.b64', 'closed-products/common05/archive-parts/part-074.b64', 'closed-products/common05/archive-parts/part-075.b64', 'closed-products/common05/archive-parts/part-076.b64', 'closed-products/common05/archive-parts/part-077.b64', 'closed-products/common05/archive-parts/part-078.b64', 'closed-products/common05/archive-parts/part-079.b64', 'closed-products/common05/archive-parts/part-080.b64', 'closed-products/common05/archive-parts/part-081.b64', 'closed-products/common05/archive-parts/part-082.b64', 'closed-products/common05/archive-parts/part-083.b64', 'closed-products/common05/archive-parts/part-084.b64', 'closed-products/common05/archive-parts/part-085.b64', 'closed-products/common05/archive-parts/part-086.b64', 'closed-products/common05/archive-parts/part-087.b64', 'closed-products/common05/archive-parts/part-088.b64', 'closed-products/common05/archive-parts/part-089.b64', 'closed-products/common05/archive-parts/part-090.b64', 'closed-products/common05/archive-parts/part-091.b64', 'closed-products/common05/archive-parts/part-092.b64', 'closed-products/common05/archive-parts/part-093.b64', 'closed-products/common05/archive-parts/part-094.b64', 'closed-products/common05/archive-parts/part-095.b64', 'closed-products/common05/archive-parts/part-096.b64', 'closed-products/common05/archive-parts/part-097.b64', 'closed-products/common05/archive-parts/part-098.b64', 'closed-products/common05/archive-parts/part-099.b64', 'closed-products/common05/archive-parts/part-100.b64', 'closed-products/common05/archive-parts/part-101.b64', 'closed-products/common05/archive-parts/part-102.b64', 'closed-products/common05/archive-parts/part-103.b64', 'closed-products/common05/archive-parts/part-104.b64', 'closed-products/literal_recovery.py', 'closed-products/restore_products.py', 'closed-products/test_restore_products.py', 'configuration.json', 'current-inventory.json', 'old-source-correspondence.json', 'old-through05-barrier.json', 'original-retained-observation.json', 'original-run-metadata.json', 'planning-schedule.json', 'prefix-selection.json', 'previous-connector-failure.json', 'resume06_bootstrap.py', 'resume06_core.py', 'resume06_delivery.py', 'resume06_native.py', 'resume06_transport.py', 'source-pairs/0-after.lean', 'source-pairs/0-before.lean', 'source-pairs/1-after.lean', 'source-pairs/1-before.lean', 'test_resume06.py'])

def bootstrap():
    path = PACKAGE / "resume06_bootstrap.py"
    raw = path.read_bytes()
    actual = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
              "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
    if path.is_symlink() or actual != BOOTSTRAP_PIN:
        raise ValueError("Whole current continuation bootstrap")
    spec = importlib.util.spec_from_file_location("resume06_native_bootstrap", path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value

B = bootstrap()
C, P, S, V, D, K = B.C, B.P, B.S, B.V, B.D, B.K
R = B.local_module("resume06_core.py", CORE_PIN)

class Runtime(D.Runtime):

    def __init__(self, args):
        original_args = copy.copy(args)
        original_args.manifest_sha256 = B.B.CURRENT_MANIFEST_PIN["sha256"]
        D.Runtime.__init__(self, original_args)
        self.args = args
        raw = B.B.B.raw_file(PACKAGE / "controls.json")
        C.need(hashlib.sha256(raw).hexdigest() == args.manifest_sha256, "Externally selected complete continuation controls")
        self.resume_manifest = C.strict(raw)
        self.resume_manifest_pin = C.pin(raw)
        C.need(self.resume_manifest["schema"] == "p196.resume06.control-files.v1"
               and set(self.resume_manifest["files"]) == EXPECTED_FILES, "Exact complete continuation control domain")
        self.resume_before = {name: C.file_pin(PACKAGE / name, 16777216) for name in EXPECTED_FILES}
        R.same(self.resume_before, self.resume_manifest["files"], "Every selected whole continuation control")
        self.resume_config = C.strict((PACKAGE / "configuration.json").read_bytes())
        self.current_inventory = C.strict((PACKAGE / "current-inventory.json").read_bytes())
        self.retained_selection = C.strict((PACKAGE / "prefix-selection.json").read_bytes())
        C.match(B.ANTECEDENT / "controls.json", self.retained_selection["old_controls"], 1048576)
        self.old_resume_manifest = C.strict((B.ANTECEDENT / "controls.json").read_bytes())
        C.need(self.old_resume_manifest["schema"] == "p196.resume7768.control-files.v1", "Literal predecessor control schema")
        R.same({name: C.file_pin(B.ANTECEDENT / name, 16777216) for name in self.old_resume_manifest["files"]},
               self.old_resume_manifest["files"], "Every complete predecessor control remains literal")
        self.old_resume_config = C.strict((B.ANTECEDENT / "configuration.json").read_bytes())
        self.old_inventory = C.strict((B.ANTECEDENT / "current-inventory.json").read_bytes())
        self.original_selection = C.strict((B.ANTECEDENT / "retained-selection.json").read_bytes())
        self.original_inventory = C.strict((B.B.CLEAN / "current-inventory.json").read_bytes())
        self.old_config = C.strict((B.B.CLEAN / "configuration.json").read_bytes())
        self.old_Root = C.strict((B.B.CLEAN / "Root-INPUT.json").read_bytes())
        self.queries = C.strict((B.B.CLEAN / "queries.json").read_bytes())
        self.selection_scope = R.source_selection(self.resume_config, self.current_inventory, self.retained_selection,
            self.old_resume_config, self.old_inventory, self.queries, self.original_inventory, self.old_config,
            self.old_Root, self.original_selection, self.config)
        root_raw = B.B.B.raw_file(PACKAGE / "Root-INPUT.json", 1048576)
        C.need(hashlib.sha256(root_raw).hexdigest() == args.root_sha256, "Externally selected genuine current Root")
        self.Root, self.Root_pin = C.strict(root_raw), C.pin(root_raw)
        R.root_authority(self.Root, self.resume_config, self.resume_manifest_pin, self.resume_before["configuration.json"],
                         self.provider, self.retained_selection)
        self.config["snapshot"] = {k: self.resume_config["source"][k] for k in ("commit", "tree", "lean_tree")}
        self.config.update(expected_modules=7768, expected_registry_fragments=694, expected_lean_files=8467, expected_input_files=8477)
        self.record.update(schema="p196.resume06.execution.v1", snapshot=self.config["snapshot"], resume_mode=R.SOURCE_MODE,
            resume_controls=self.resume_manifest_pin, Root_input=self.Root_pin, current_runtime=self.resume_config["current_runtime"],
            historical_endpoint_requests=0, historical_object_reuse=0, inherited_replay_credit=0, full_scope_acceptance=False,
            prior_connector_requests=1, prior_connector_bytes=0, new_original_four_requests=0, new_common04_common05_requests=0)
        self.owned_objects = self.resume_barrier = self.retained_bridge_pin = None
        self.prefix_original_barrier = self.prefix_custody = None
        C.atomic(self.evidence / "execution.json", self.record)
        self.observe_controls("before")
        _, observed = self.command(["git", "--no-replace-objects", "-C", str(PACKAGE.parent.parent), "cat-file", "-p", self.provider["GITHUB_SHA"]],
                                   self.workspace, 60, "resume-ci-parents")
        C.need(K.commit_parents((observed / "stdout.log").read_bytes()) == [self.Root["ci_parent"], self.Root["source"]["commit"]],
               "Exact selected CI parent followed by actual isolated repaired source")

    def observe_controls(self, when):
        B.B.B.shared_manifest()
        B.B.current_shared_manifest()
        got = {name: C.file_pin(PACKAGE / name, 16777216) for name in self.resume_manifest["files"]}
        R.same(got, self.resume_before, "Every current and nested historical control remains literal")
        R.same({name: C.file_pin(B.ANTECEDENT / name, 16777216) for name in self.old_resume_manifest["files"]},
               self.old_resume_manifest["files"], "Complete predecessor control identity")
        C.match(B.ANTECEDENT / "controls.json", self.retained_selection["old_controls"], 1048576)
        C.match(B.ANTECEDENT / "Root-INPUT.json", self.retained_selection["old_Root"], 1048576)
        C.match(PACKAGE / "Root-INPUT.json", self.Root_pin, 1048576)
        return C.atomic(self.evidence / ("resume-controls-" + when + ".json"),
            {"controls": self.resume_manifest_pin, "Root_input": self.Root_pin, "files": got}, initial=True)

    def runtime_unchanged(self):
        D.Runtime.runtime_unchanged(self)
        B.B.B.shared_manifest()
        B.B.current_shared_manifest()
        R.same({name: C.file_pin(PACKAGE / name, 16777216) for name in self.resume_manifest["files"]},
               self.resume_before, "All complete current source controls unchanged")
        C.match(B.ANTECEDENT / "controls.json", self.retained_selection["old_controls"], 1048576)
        C.match(B.ANTECEDENT / "Root-INPUT.json", self.retained_selection["old_Root"], 1048576)
        C.match(PACKAGE / "Root-INPUT.json", self.Root_pin, 1048576)
        return True

    def fixtures(self):
        D.Runtime.fixtures(self)
        for path, output, schema, count, name in (
            (B.B.CLEAN / "test_clean.py", "clean-owned-cases.json", "p196.clean7768.owned-cases.v1", 40, "clean-owned-cases"),
            (B.ANTECEDENT / "test_resume.py", "resume-owned-cases.json", "p196.resume7768.owned-cases.v1", 40, "resume-owned-cases"),
            (PACKAGE / "test_resume06.py", "resume06-owned-cases.json", "p196.resume06.owned-cases.v1", 40, "resume06-owned-cases")):
            self.command([sys.executable, "-I", "-B", str(path), "--out", str(self.evidence / output)], path.parent, 180, name)
            row = C.strict((self.evidence / output).read_bytes())
            C.need(row["schema"] == schema and row["status"] == "PASSED" and type(row["ran"]) is int
                   and row["ran"] == row["expected"] == count and len(set(row["methods"])) == count
                   and not row["errors"] and not row["failures"] and not row["skipped"], "Every unfiltered continuation case completes")
        for name, sources, entry, report in (
            ("carrier-original28-cases", ["antecedent-tests/test_recovery.py", "antecedent-tests/recover_archive.py", "antecedent-tests/MANIFEST.json"],
             "test_recovery.py", "carrier-original28-cases.json"),
            ("carrier-current16-cases", ["test_restore_products.py", "restore_products.py", "literal_recovery.py", "MANIFEST.json"],
             "test_restore_products.py", "carrier-current16-cases.json")):
            directory = self.workspace / name
            directory.mkdir(mode=0o700)
            before = {}
            for relative in sources:
                original = PACKAGE / "closed-products" / relative
                target = directory / Path(relative).name
                identity = C.file_pin(original, 1048576)
                shutil.copyfile(original, target)
                C.match(target, identity, 1048576)
                before[target.name] = identity
            self.command([sys.executable, "-I", "-B", str(directory / entry)], directory, 180, name)
            R.same({n: C.file_pin(directory / n, 1048576) for n in before}, before, "Literal disposable fixture copies remain exact")
            raw = (directory / "CASES.json").read_bytes()
            C.atomic(self.evidence / report, C.strict(raw), initial=True)
        R.validate_fixture_reports(self.evidence)
        C.need(self.runtime is None, "Fixture phase precedes native runtime preparation")
        self.observe_controls("after-fixtures")

    def preflight(self):
        C.need(not (self.repo / "lean/.lake").exists() and not (self.repo / "lean/.lake").is_symlink(),
               "No initial object, cache or replay ledger")
        self.source = self.inputs()
        R.same(self.source["files"], self.current_inventory, "Every current8477 native input")
        C.need(self.git("rev-parse", "HEAD:lean/P196").decode().strip() == self.resume_config["source"]["P196_tree"],
               "Whole actual current P196 subtree")
        C.need(K.commit_parents(self.git("cat-file", "-p", "HEAD")) == [self.resume_config["sole_source_parent"]],
               "Sole exact preceding isolated source")
        self.selection, self.source_correspondence = R.source_bridge(self.source, self.resume_config, self.retained_selection,
            self.old_resume_config, self.old_inventory, self.original_inventory, self.original_selection)
        C.atomic(self.evidence / "source-correspondence.json", self.source_correspondence, initial=True)
        C.atomic(self.evidence / "compilation-partitions.json", self.selection, initial=True)
        C.atomic(self.evidence / "inputs-before.json", {"source": self.source_key(), "files": self.source["files"]}, initial=True)
        report = self.evidence / "source-rules.json"
        self.command([sys.executable, "-B", str(self.repo / "tools/verify.py"), "--rules-only", "--report-json", str(report)],
                     self.repo, 300, "literal-source-rules")
        body = C.strict(report.read_bytes())
        C.need(body["status"] == "passed" and body["mode"] == "rules-only" and body["errors"] == []
               and body["source_modules_sha256"] == self.source["modules_sha256"]
               and body["source_tree_sha256"] == self.source["source_tree_sha256"]
               and all(body["phases"][k]["status"] == "not-run" for k in ("build", "kernel_replay", "axioms")),
               "Literal complete current source preflight")
        self.record.update(source=self.source_key(), source_rules=C.file_pin(report), schedule=C.pin(C.encoded(self.selection)),
                           source_correspondence=C.pin(C.encoded(self.source_correspondence)))
        C.atomic(self.evidence / "execution.json", self.record)

    def check_after(self):
        D.Runtime.check_after(self);self.observe_controls("after")

    def artifact_delivery(self):
        path=Path(self.args.artifact_map).resolve()
        C.need(path.is_relative_to(self.temp) and path.is_file() and not path.is_symlink(),"Owned exact current artifact delivery")
        value=R.current_delivery(path.read_bytes(),self.selection,self.args.partition if self.args.mode=="compile" else S.BATCHES,self.provider)
        C.atomic(self.evidence/"artifact-delivery.json",value,initial=True);return value

    def resume_restore(self,index):
        delivered=self.artifact_delivery();products=Path(self.args.products).resolve()
        C.need(products.is_relative_to(self.temp) and not products.is_relative_to(self.repo),"Owned current-product staging")
        prefix,barrier=R.restore(products,self.repo/"lean/.lake/build",self.selection,index,self.source_key(),self.source_correspondence,
          self.runtime_key,self.provider,self.config["public_handoff"],self.evidence,delivered,self.Root,self.Root_pin,
          self.resume_manifest_pin,self.resume_before["configuration.json"],self.source["files"],self.old_inventory,self.original_inventory,
          self.queries,self.config["toolchain"],self.retained_selection)
        self.resume_barrier=barrier;self.retained_bridge_pin=barrier["retained_bridge"]
        self.record.update(retained_bridge=self.retained_bridge_pin,
           prerequisite_barrier=C.file_pin(self.evidence/"resume-prerequisite-barrier.json",16777216),
           historical_object_reuse=1307,historical_endpoint_requests=0)
        C.atomic(self.evidence/"execution.json",self.record);return prefix

    def run_queries(self,rows,retained=False,index=None):
        querydir=self.workspace/"current-types";querydir.mkdir(mode=0o700)
        copies=self.evidence/"query-sources";copies.mkdir(mode=0o700);records=[]
        for ordinal,row in rows:
            raw=K.type_audit(row);path=querydir/("Types%03d.lean"%ordinal)
            path.write_bytes(raw);(copies/path.name).write_bytes(raw)
            observed,directory=self.command(["lake","env","lean",str(path)],self.repo/"lean",min(1205,self.remaining(600)),"public-types-%03d"%ordinal)
            C.need(path.read_bytes()==raw,"Whole query source unchanged")
            axioms=C.observe_axioms((directory/"stdout.log").read_bytes()+(directory/"stderr.log").read_bytes(),row["public_declarations"])
            records.append({"index":ordinal,"module":row["module"],"source":row["source"],"query":C.pin(raw),
                            "public_names":row["public_declarations"],"phase":observed,"observed_axioms":axioms})
        body={"schema":"p196.resume06.retained-public-queries.v1" if retained else "p196.clean7768.public-queries.v1",
              "records":records,"modules":len(records),"public_queries":sum(len(r["public_names"]) for r in records)}
        if retained:body["partitions"]=[0,1,2,3,4,5]
        else:body["partition"]=index
        if retained:C.need(body["modules"]==5 and body["public_queries"]==13,"Freshly rerun all retained prefix queries")
        return C.atomic(self.evidence/"public-types-and-axioms.json",body,initial=True)

    def retained(self):
        C.need(self.args.partition is None and self.provider["GITHUB_JOB"] == "retained", "Exact current retained-prefix consumer")
        self.prepare(False)
        R.same(self.runtime_key, self.retained_selection["runtime_key"], "Exact official runtime before any selected acquisition")
        bridge = self.workspace / "retained-bridge"
        bridge.mkdir(mode=0o700)
        (bridge / "products").mkdir(mode=0o700)
        # The literal offline reader reconstructs already-closed ZIP bytes only.
        self.command([sys.executable, "-I", "-B", str(PACKAGE / "closed-products/restore_products.py"),
            "--manifest", str(PACKAGE / "closed-products/MANIFEST.json"), "--carriers", str(PACKAGE / "closed-products"),
            "--output", str(bridge / "closed-products")], self.workspace, 180, "closed-product-byte-restoration")
        _, carriers = R.bounded_json(PACKAGE / "closed-products/MANIFEST.json", 1048576)
        for index in (4, 5):
            role = "common%02d" % index
            selected = carriers["roles"][role]
            delivery = self.retained_selection["old_delivery"]["parts"][index - 4]
            local = bridge / "closed-products" / role
            census = R.T.extract_selected(local / "product.zip", bridge / "products" / delivery["artifact_name"],
                selected["original_zip"], self.retained_selection["closed_product_manifests"][str(index)],
                "product", self.retained_selection["bounds"])
            C.atomic(local / "MEMBERS.json", census, initial=True)
        R.validate_closed_products(bridge / "closed-products", bridge / "products", self.retained_selection)
        token = os.environ.pop("P196_RESUME06_ARCHIVE_TOKEN", "")
        R.T.acquire_one(bridge / "acquisition", bridge / "products", self.retained_selection, self.Root, token)
        token = ""
        prefix, old, directories, custody = R.complete_custody(bridge, self.selection, self.runtime_key,
            self.config["public_handoff"], self.retained_selection, self.Root, self.old_inventory, self.original_inventory,
            self.queries, self.config["toolchain"])
        self.prefix_original_barrier, self.prefix_custody = old, custody
        custody_pin = C.atomic(self.evidence / "closed-prefix-custody.json", custody, initial=True)
        C.atomic(bridge / "source-bridge.json", self.source_correspondence, initial=True)
        C.atomic(bridge / "old-prefix.json", prefix, initial=True)
        C.atomic(bridge / "old-prefix-barrier.json", old, initial=True)
        # This is the unchanged installer. All journals and full producer proofs
        # have already passed; no object is installed by any preceding step.
        R.install_payloads(self.repo / "lean/.lake/build", directories, prefix["files"], prefix["modules"], old["objects"],
                           self.config["public_handoff"], self.config["toolchain"])
        self.record.update(historical_endpoint_requests=1, historical_object_reuse=1307, closed_original_custody=custody_pin)
        C.atomic(self.evidence / "execution.json", self.record)
        querypin = self.run_queries([(i, row) for i, row in enumerate(self.queries)
            if self.selection["module_owners"][row["module"]] < 6], retained=True)
        R.same(K.object_rows(self.repo, old["modules"], self.config["toolchain"]), old["objects"],
               "All1307 old objects, traces and replay keys stay exact across fresh queries")
        self.owned_objects = old["objects"]
        C.atomic(self.evidence / "current-owned-objects.json", self.owned_objects, initial=True)
        C.need(self.current_compilation_calls() == [] and self.call_evidence() == {}, "Query refresh grants no compile or replay credit")
        C.need(not (self.repo / "lean/.lake/kernel-replay-ok.json").exists(), "No initial or query-created replay ledger")
        self.check_after()
        self.record.update(status="PASSED_REVALIDATED_PREFIX_ONLY", fresh_compiled_modules=0, fresh_public_queries=13,
            public_type_and_axiom_queries=querypin, retained_compilations=1307, kernel_replay_acceptance=False)
        C.atomic(self.evidence / "execution.json", self.record)

    def compile(self):
        index=self.args.partition
        C.need(type(index) is int and 6<=index<S.BATCHES and self.provider["GITHUB_JOB"]==S.job(index),"Exact remaining current producer job")
        self.prepare(False);prefix=self.resume_restore(index)
        C.atomic(self.evidence/"public-object-prefix.json",prefix,initial=True)
        phase,_=self.command(S.command(self.selection,index),self.repo/"lean",min(18480,self.remaining(900)),"public-shared-compile")
        self.build_phase=phase;own=S.part(self.selection,index)["targets"]
        objects=K.object_rows(self.repo,own,self.config["toolchain"])
        querypin=self.run_queries(K.query_rows(self.queries,self.selection,index),index=index)
        R.same(K.object_rows(self.repo,own,self.config["toolchain"]),objects,"Fresh current objects/traces/keys unchanged across queries")
        self.owned_objects=objects;C.atomic(self.evidence/"current-owned-objects.json",objects,initial=True)
        C.need(not (self.repo/"lean/.lake/kernel-replay-ok.json").exists(),"Compiling/querying grants no replay ledger")
        C.need(self.call_evidence()=={},"No compilation or query is promoted to official replay")
        calls=self.current_compilation_calls();self.check_after()
        result=S.emit(self.repo/"lean/.lake/build",self.workspace/"public-objects",self.selection,index,self.source_key(),self.runtime_key,
                      self.provider,phase,self.config["public_handoff"],prefix,calls,self.runtime["context_body"],S.module_pins(self.source["files"]))
        self.record.update(status="PASSED_CURRENT_SUFFIX_BATCH_ONLY",public_artifact_manifest=C.pin(C.encoded(result)),
          public_type_and_axiom_queries=querypin,fresh_compiled_modules=len(own),
          exact_prerequisite_objects=len(prefix["modules"]),retained_prefix_compilations=1307,kernel_replay_acceptance=False)
        C.atomic(self.evidence/"execution.json",self.record)

    def verify(self):
        C.need(self.args.partition is None and self.provider["GITHUB_JOB"]=="verify","Exact resumed final verifier")
        self.prepare(True);union=self.resume_restore(S.BATCHES)
        C.need(set(union["modules"])==set(self.source["modules_sha256"]),"Complete current family from1307 validated and6461 fresh compilations")
        C.atomic(self.evidence/"public-object-union.json",union,initial=True)
        ledger=self.repo/"lean/.lake/kernel-replay-ok.json"
        C.need(not ledger.exists() and not ledger.is_symlink(),"No initial replay ledger; every module must be replayed")
        native=self.evidence/"native";native.mkdir(mode=0o700)
        report_path=native/"final-verification.json"
        self.command([sys.executable,"-B",str(self.repo/"tools/verify.py"),"--report-json",str(report_path)],
                     self.repo,min(18480,self.remaining(1500)),"literal-full-verifier")
        original=C.strict(report_path.read_bytes())
        literals=[];shared_started=None
        for index,audit in enumerate(self.config["audits"]):
            start=time.monotonic()
            if index==3:shared_started=start
            seconds=min(audit["timeout_seconds"],self.remaining(600))
            if index>=3:seconds=min(seconds,300-(start-shared_started))
            C.need(seconds>0,"Exact shared literal-audit step exhausted")
            caller=[s.replace("$ROOT",str(self.repo)) for s in audit["command"][3:]]
            phase,directory=self.command(["lake","env",str(self.audit_entries[audit["name"]]),*caller],
                                         self.repo/"lean",seconds,audit["phase"])
            raw=(directory/"stdout.log").read_bytes()+(directory/"stderr.log").read_bytes()
            observed=C.observe_axioms(raw,audit["endpoints"])
            literals.append({"name":audit["name"],"source":audit["identity"],
                             "original_command":[s.replace("$ROOT",str(self.repo)) for s in audit["command"]],
                             "effective_native_arguments":C.audit_arguments(audit,self.repo,caller),
                             "command":phase,"observed_axioms":observed,"started_monotonic":start,
                             "finished_monotonic":time.monotonic(),"mathematical_scope":audit.get("scope",audit.get("conditional_scope"))})
            C.atomic(self.evidence/"literal-audits.json",{"audits":literals},initial=index==0)
        replay_rows=self.call_evidence()
        C.need(self.current_compilation_calls()==[],"Final full verification recompiles no P196 prerequisite")
        accepted=V.accept(original,self.source,self.config,replay_rows,self.runtime)
        complete_literals=V.literals(literals,self.config["audits"])
        ledger_body=C.strict(ledger.read_bytes())
        C.need(ledger_body==original["phases"]["kernel_replay"]["accepted_module_keys"]
               and len(ledger_body)==self.config["expected_modules"],"Complete fresh replay ledger equals current report")
        build_streams=original["phases"]["build"]["complete_streams"]
        C.need(build_streams["complete"] is True and build_streams["overflow"] is False,"Original build capture complete")
        captured=C.strict((native/"native-build-capture.json").read_bytes())
        C.need(captured==build_streams and captured["argv_exact"] is True
               and captured["cwd"]==str(self.repo/"lean"),"Whole original capture and embedded report agree")
        stream_total=0
        for name in ("stdout","stderr"):
            row=captured["streams"][name]
            C.need(row["path"]=="native-build."+name,"Exact original build-stream path")
            identity={k:row[k] for k in ("bytes","sha256","git_blob")}
            C.match(native/row["path"],identity,16777216)
            stream_total+=identity["bytes"]
        C.need(type(captured["retained_bytes"]) is int and captured["retained_bytes"]==stream_total
               and stream_total<=16777216 and captured["maximum_combined_bytes"]==16777216,
               "Complete original build streams independently rehashed")
        self.check_after()
        K.same(K.object_rows(self.repo,self.source["modules_sha256"],self.config["toolchain"]),self.resume_barrier["objects"],
               "All7768 objects/traces/replay keys equal their explicitly validated producers after every replay and audit")
        self.record.update(status="PASSED_RESUMED_CURRENT_7768_NATIVE_GATE",full_verifier=C.file_pin(report_path),
          fresh_replay_ledger=C.file_pin(ledger),accepted_full_scope=accepted,literal_audits=complete_literals,
          retained_compilations=1307,fresh_compilations=6461,fresh_replays=7768,fresh_public_queries=1031,current_object_family=7768,
          inherited_replay_credit=0,final_repository_acceptance=False,Root_acceptance=None)
        C.atomic(self.evidence/"execution.json",self.record)

    def capture_acquisition_state(self):
        folder = self.workspace / "retained-bridge/acquisition"
        rows = {}
        if folder.exists():
            C.need(folder.is_dir() and not folder.is_symlink(), "Ordinary current carrier acquisition directory")
            path = folder / "acquisition.json"
            if path.exists():
                raw, value = K.bounded_json(path, 1048576)
                rows["separately_selected_retained_carrier"] = {"identity": C.pin(raw), "complete_journal": value}
        return C.atomic(self.evidence / "current-original-acquisition-observation.json",
            {"schema": "p196.resume06.original-acquisition-observation.v1", "mode": self.args.mode, "journals": rows,
             "previous_connector_failure": self.retained_selection["previous_connector_failure"],
             "prior_connector_requests": 1, "prior_connector_bytes": 0, "automatic_retry": False,
             "new_original_four_requests": 0, "new_common04_common05_requests": 0,
             "original_LOG_requests": 0, "full_scope_acceptance": False}, initial=True)

    def finish(self,error=None):
        os.environ.pop("P196_RESUME06_ARCHIVE_TOKEN",None)
        try:self.record["complete_original_journal_observation"]=self.capture_acquisition_state()
        except BaseException as failure:
            error=error or failure
            self.record["original_journal_observation_error"]={"type":type(failure).__name__,"message":str(failure)}
        D.Runtime.finish(self,error)
        try:
            if self.record["status"]=="PASSED_REVALIDATED_PREFIX_ONLY":
                manifest=R.seal_bridge(self.workspace/"retained-bridge",self.evidence,self.retained_selection,
                   self.source_correspondence,self.provider,self.Root_pin,self.resume_manifest_pin,
                   self.resume_before["configuration.json"],self.prefix_original_barrier,self.prefix_custody)
                print("RESUME_CURRENT_PREFIX "+json.dumps({"manifest":manifest,"retained_compilations":1307,
                  "fresh_compilations":0,"fresh_public_queries":13,"inherited_replay_credit":0,"native_acceptance":False},sort_keys=True),flush=True)
            elif self.record["status"]=="PASSED_CURRENT_SUFFIX_BATCH_ONLY":
                manifest=R.seal_product(self.workspace/"public-objects",self.evidence,self.Root_pin,self.resume_manifest_pin,
                   self.resume_before["configuration.json"],self.owned_objects,self.retained_bridge_pin)
                print("RESUME_CURRENT_PRODUCT "+json.dumps({"manifest":manifest,"partition":self.args.partition,"native_acceptance":False},sort_keys=True),flush=True)
        except BaseException as failure:
            self.record.update(status="FAILED_OR_INCOMPLETE",seal_error={"type":type(failure).__name__,"message":str(failure)})
            C.atomic(self.evidence/"execution.json",self.record)
            path=self.workspace/"diagnostic-census.json";C.atomic(path,self.diagnostics(),initial=not path.exists())
        print("PUBLIC_P196_RESUME06_RESULT "+json.dumps({"status":self.record["status"],"mode":self.args.mode,
          "partition":self.args.partition,"source":self.resume_config["source"],"execution":C.file_pin(self.evidence/"execution.json"),
          "inherited_replay_credit":0,"Root_acceptance":None,"final_repository_acceptance":False},sort_keys=True),flush=True)
        return 0 if self.record["status"] in ("PASSED_REVALIDATED_PREFIX_ONLY","PASSED_CURRENT_SUFFIX_BATCH_ONLY","PASSED_RESUMED_CURRENT_7768_NATIVE_GATE") else 1

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--mode",choices=("retained","compile","verify"),required=True)
    parser.add_argument("--resume-common06-prefix",action="store_true",required=True);parser.add_argument("--partition",type=int)
    for name in ("repo","evidence","manifest-sha256","root-sha256","products","artifact-map"):parser.add_argument("--"+name,required=True)
    args=parser.parse_args()
    C.need((args.mode=="compile" and type(args.partition) is int and 6<=args.partition<S.BATCHES)
       or (args.mode in ("retained","verify") and args.partition is None),"Exact prefix30suffix/final stage domain")
    for value in (args.manifest_sha256,args.root_sha256):C.need(re.fullmatch(r"[0-9a-f]{64}",value),"Independent whole runtime authority")
    runtime=None;error=None
    def deadline(signum,frame):raise TimeoutError("Whole unchanged20880-second resumed bound")
    signal.signal(signal.SIGALRM,deadline);signal.signal(signal.SIGTERM,deadline);signal.alarm(20880)
    C.limits(cpu=20880,address=8589934592)()
    try:
        runtime=Runtime(args);runtime.fixtures();runtime.preflight()
        if args.mode=="retained":runtime.retained()
        elif args.mode=="compile":runtime.compile()
        else:runtime.verify()
    except BaseException as failure:
        error=failure
        if runtime is not None:(runtime.evidence/"driver-error.txt").write_text(traceback.format_exc(),encoding="utf-8")
        else:traceback.print_exc()
    os.environ.pop("P196_RESUME06_ARCHIVE_TOKEN",None)
    if runtime is None:return 1
    result=runtime.finish(error);signal.alarm(0);return result

if __name__ == "__main__": raise SystemExit(main())
