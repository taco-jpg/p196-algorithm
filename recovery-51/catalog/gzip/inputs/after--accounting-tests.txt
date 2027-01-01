"""Focused maintenance accounting regressions; all command effects are synthetic.

These tests exercise real byte composition, strict original-payload readers,
filesystem captures, and partial-write evidence. They do not call Git, a native
tool, a network service, or any publication function.
"""
from pathlib import Path
import copy
import contextlib
import csv
import gzip
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

import maintenance_history_accounting as accounting
import reconcile_consolidated_branches as reconcile


class MaintenanceAccountingTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="p196-accounting-test-")
        self.addCleanup(self.temporary.cleanup)
        self.directory = Path(self.temporary.name).resolve()
        self.repo = self.directory / "repo"
        self.repo.mkdir()
        self.base = "a" * 40
        tools = Path(accounting.__file__).resolve().parent
        self.control_bodies = {
            name: (tools / Path(name).name).read_bytes()
            for name in accounting.CONTROL_PINS
        }
        self.control_bodies["tools/maintenance_history_accounting.py"] = (
            Path(accounting.__file__).read_bytes())
        self.fields = accounting.fields_from_generator(
            self.control_bodies["tools/research_catalog.py"])
        self.originals, self.initial, self.rows, self.moves = {}, {}, [], []
        for number, (name, old) in enumerate(accounting.LIVE.items()):
            prefix = ("Original header " + str(number) + "\n").encode()
            original = prefix + b"original observation\nstable footer\n"
            prior = prefix + b"prior observation\nstable footer\n"
            self.originals[old], self.initial[name] = original, prior
            edit = self.edit(name, original, prior)
            edit.update(reference_policy="live",
                        role="live-branch-maintenance-record",
                        upstream_history_intake={"historical_count": 800,
                                                 "accepted_at_original_path": False})
            self.rows.append(edit)
            self.moves.append({
                "old_path": old, "new_path": name,
                "old_blob": accounting.L.ident(original)["git_blob"],
                "new_blob": accounting.L.ident(prior)["git_blob"],
                "old_mode": "100644", "new_mode": "100644",
                "reference_policy": "live", "immutable": False,
                "reason": "Synthetic original history move",
                "earlier_observation": {"keep": ["original", "history"]},
            })
        for number, name in enumerate(accounting.OUTPUTS):
            if name == accounting.CSV_PATH:
                original = self.csv_bytes(None, "original.txt")
                prior = self.csv_bytes(123, "prior.txt")
            elif name == accounting.S.SOURCE_PATH:
                original = b'{"scope":"literal original source catalog"}\n'
                prior = self.source_gzip(b'{"scope":"prior generated source catalog"}\n')
            elif name == accounting.COMPRESSED:
                original = gzip.compress(b"original archive listing\n", mtime=0)
                prior = gzip.compress(b"prior archive listing\n", mtime=0)
            else:
                original = ("original catalog " + str(number) + "\n").encode()
                prior = ("prior catalog " + str(number) + "\n").encode()
            old_name = accounting.S.LEGACY_PATH if name == accounting.S.SOURCE_PATH else name
            self.originals[old_name], self.initial[name] = original, prior
            self.rows.append(self.edit(name, original, prior, binary=name in accounting.BINARY_OUTPUTS))
            if name == accounting.S.SOURCE_PATH:
                transition = copy.deepcopy(accounting.S.TRANSITION)
                transition["original"] = transition["prior"] = accounting.L.ident(original)
                selected = mock.patch.object(accounting.S, "TRANSITION", transition)
                selected.start(); self.addCleanup(selected.stop)
                self.moves.append({
                    "old_path": old_name, "new_path": name,
                    "old_blob": accounting.L.ident(original)["git_blob"],
                    "new_blob": accounting.L.ident(prior)["git_blob"],
                    "old_mode": "100644", "new_mode": "100644",
                    "reference_policy": "live", "immutable": False,
                    "reason": "Owned exact source-catalog encoding fixture",
                    "catalog_source_encoding": copy.deepcopy(transition),
                })
        self.untouched = {
            "path": "docs/unrelated.md", "old_blob": "1" * 40, "new_blob": "2" * 40,
            "reason": "Unrelated row must remain exact", "historical_count": 37,
        }
        self.document = {
            "schema_version": 1, "base_commit": accounting.BASE,
            "historical_summary": {"retained": [37, 77, 800]},
            "moves": self.moves, "edits": self.rows + [self.untouched],
            "new_files": [{"path": "docs/unrelated-new.json", "blob": "3" * 40,
                           "mode": "100644", "reason": "Unrelated addition"}],
        }
        self.git_calls = []
        self.tree_override = None
        self.reset_fixture()
        patch = mock.patch.object(accounting, "git", side_effect=self.fake_git)
        patch.start()
        self.addCleanup(patch.stop)
        patch = mock.patch.object(
            accounting.subprocess, "run",
            side_effect=AssertionError("Unexpected executable invocation"))
        self.process = patch.start()
        self.addCleanup(patch.stop)

    @staticmethod
    def source_gzip(raw):
        compressed = gzip.compress(raw, compresslevel=9, mtime=0)
        return compressed[:9] + b"\xff" + compressed[10:]

    @staticmethod
    def edit(name, original, prior, *, binary=False):
        row = {
            "path": name, "old_blob": accounting.L.ident(original)["git_blob"],
            "new_blob": accounting.L.ident(prior)["git_blob"],
            "old_sha256": accounting.L.ident(original)["sha256"],
            "new_sha256": accounting.L.ident(prior)["sha256"],
            "old_bytes": len(original), "new_bytes": len(prior),
            "old_mode": "100644", "new_mode": "100644",
            "reason": "Exact synthetic prior transformation",
            "original_annotation": {"retained": True},
        }
        if not binary:
            row["content_edits"] = [
                {"offset": 0, "old": original.decode(), "new": prior.decode()}]
        return row

    def csv_bytes(self, size, other="rendered.txt"):
        values = [{field: "" for field in self.fields}]
        values[0].update(path=other, kind="source", entry_type="source",
                         bytes="7", sha256="4" * 64)
        if size is not None:
            row = {field: "" for field in self.fields}
            row.update(path=accounting.MAP, kind="generated-input-binding",
                       entry_type="generated-input-binding", bytes=str(size),
                       sha256="", evidence_status="migration-input-binding-metadata")
            values.append(row)
        stream = io.StringIO(newline="")
        writer = csv.DictWriter(stream, fieldnames=self.fields, lineterminator="\n")
        writer.writeheader()
        writer.writerows(values)
        return stream.getvalue().encode()

    def put(self, name, raw):
        target = self.repo / name
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.is_symlink():
            target.unlink()
        target.write_bytes(raw)
        target.chmod(0o644)

    def reset_fixture(self):
        self.tree_override = None
        for name, raw in {**self.initial, **self.control_bodies}.items():
            self.put(name, raw)
        self.put(accounting.MAP, accounting.L.enc(self.document))
        self.seal_index()

    def seal_index(self):
        names = sorted(set(self.initial) | set(self.control_bodies) | {accounting.MAP})
        self.index = b"".join(
            ("100644 " + accounting.L.ident((self.repo / name).read_bytes())["git_blob"]
             + " 0\t" + name).encode() + b"\0" for name in names)

    def fake_git(self, repo, *args):
        self.assertEqual(Path(repo), self.repo)
        self.git_calls.append(args)
        if args == ("rev-parse", "--show-toplevel"):
            return (str(self.repo) + "\n").encode()
        if args == ("rev-parse", "HEAD"):
            return (self.base + "\n").encode()
        if args == ("rev-parse", "--abbrev-ref", "HEAD"):
            return b"HEAD\n"
        if args == ("ls-files", "--stage", "-z"):
            return self.index
        if args[:4] == ("ls-tree", "-z", accounting.BASE, "--"):
            records = []
            for name in args[4:]:
                raw = self.originals[name]
                mode, kind, blob = "100644", "blob", accounting.L.ident(raw)["git_blob"]
                if self.tree_override == name:
                    kind = "tree"
                records.append((mode + " " + kind + " " + blob + "\t" + name).encode() + b"\0")
            return b"".join(records)
        if args[:2] == ("cat-file", "blob") and len(args) == 3:
            found = [raw for raw in self.originals.values()
                     if accounting.L.ident(raw)["git_blob"] == args[2]]
            self.assertTrue(found)
            self.assertTrue(all(raw == found[0] for raw in found))
            return found[0]
        self.fail("Unexpected Git operation: " + repr(args))

    def images(self):
        result = {}
        for name in (*self.initial, *self.control_bodies, accounting.MAP):
            target = self.repo / name
            if target.is_symlink():
                result[name] = ("symlink", os.readlink(target))
            else:
                result[name] = (target.read_bytes(), target.stat().st_mode & 0o777)
        return result

    def finals(self):
        return {name: raw.replace(b"prior observation", b"next observation")
                for name, raw in self.initial.items() if name in accounting.LIVE}

    def reader(self):
        view = accounting.migration.PhysicalMigration(
            self.repo, json.loads((self.repo / accounting.MAP).read_bytes()))
        view._baseline = {
            name: (accounting.L.ident(raw)["git_blob"], "100644", "blob")
            for name, raw in self.originals.items()
        }
        def original_blob(old, row):
            view._bind_before(old, row)
            raw = self.originals[old]
            self.assertEqual(accounting.L.ident(raw)["git_blob"], row["old_blob"])
            return raw
        view._original_blob = original_blob
        return view

    def rendered(self, map_size):
        result = {}
        for number, name in enumerate(accounting.OUTPUTS):
            if name == accounting.CSV_PATH:
                raw = self.csv_bytes(map_size)
            elif name == accounting.S.SOURCE_PATH:
                raw = self.source_gzip(b'{"scope":"new generated source catalog"}\n')
            elif name == accounting.COMPRESSED:
                raw = gzip.compress(b"new archive listing\n", mtime=0)
            else:
                raw = ("new catalog " + str(number) + "\n").encode()
            result[name] = raw
        return result

    def read_image(self, root, record):
        raw = accounting.L.bind(root, record["image"])
        return gzip.decompress(raw) if record["codec"] == "gzip" else raw

    def test_live_update_preserves_originals_metadata_and_external_images(self):
        before, index = self.images(), self.index
        old_map = (self.repo / accounting.MAP).read_bytes()
        output = self.directory / "history"
        finals = self.finals()
        accounting.update_history(self.repo, output, self.base, finals)
        after = json.loads((self.repo / accounting.MAP).read_bytes())
        view = self.reader()
        for name, old in accounting.LIVE.items():
            self.assertEqual((self.repo / name).read_bytes(), finals[name])
            self.assertEqual(view.read_before(old), self.originals[old])
            row = next(row for row in after["edits"] if row["path"] == name)
            prior = next(row for row in self.rows if row["path"] == name)
            for key in ("old_blob", "old_sha256", "old_bytes", "old_mode",
                        "original_annotation", "upstream_history_intake"):
                self.assertEqual(row[key], prior[key])
            self.assertEqual(len(row["maintenance_history_followups"]), 1)
        self.assertEqual(after["historical_summary"], self.document["historical_summary"])
        self.assertEqual(after["new_files"], self.document["new_files"])
        self.assertEqual(after["edits"][-1], self.untouched)
        self.assertEqual(self.index, index)
        for name in accounting.OUTPUTS:
            self.assertEqual(self.images()[name], before[name])
        out = output / "accounting"
        transaction = json.loads((out / "transaction.json").read_bytes())
        inverse = json.loads((out / "map-splices-and-inverse.json").read_bytes())["inverse"]
        self.assertEqual(accounting.replay(
            (self.repo / accounting.MAP).read_bytes(), inverse, accounting.L), old_map)
        for name, images in transaction["images"].items():
            self.assertEqual(self.read_image(out, images["before"]), before[name][0])
            self.assertEqual(self.read_image(out, images["prepared"]),
                             (self.repo / name).read_bytes())
        self.assertEqual(json.loads((out / "receipt.json").read_bytes())["status"],
                         "APPLIED_PRESERVATION_ACCOUNTING")
        self.process.assert_not_called()

    def test_history_rejects_wrong_rows_modes_inverses_and_source_owners(self):
        name = next(iter(accounting.LIVE))
        old = accounting.LIVE[name]
        cases = ("payload", "mode", "row", "frozen", "inverse", "new-owner",
                 "original-type", "control", "source-coverage", "symlink")
        for number, case in enumerate(cases):
            with self.subTest(case=case):
                self.reset_fixture()
                doc = copy.deepcopy(self.document)
                if case == "payload":
                    self.put(name, b"unaccounted edit\n")
                elif case == "mode":
                    (self.repo / name).chmod(0o755)
                elif case == "row":
                    doc["moves"][0]["new_blob"] = "f" * 40
                elif case == "frozen":
                    doc["moves"][0]["immutable"] = True
                elif case == "inverse":
                    doc["edits"][0]["content_edits"][0]["old"] = "wrong original\n"
                elif case == "new-owner":
                    doc["new_files"].append({
                        "path": name, "blob": accounting.L.ident(self.initial[name])["git_blob"],
                        "mode": "100644", "reason": "Must not adopt a new-file owner"})
                elif case == "original-type":
                    self.tree_override = old
                elif case == "control":
                    self.put("tools/maintenance_history_accounting.py", b"changed helper\n")
                elif case == "source-coverage":
                    self.put("tools/source_coverage.py", b"unreviewed coverage writer\n")
                elif case == "symlink":
                    target = self.directory / "synthetic-external.txt"
                    target.write_bytes(self.initial[name])
                    (self.repo / name).unlink()
                    (self.repo / name).symlink_to(target)
                if doc != self.document:
                    self.put(accounting.MAP, accounting.L.enc(doc))
                    self.seal_index()
                before = self.images()
                out = self.directory / ("guard-" + str(number))
                with self.assertRaises(ValueError):
                    accounting.update_history(self.repo, out, self.base, self.finals())
                self.assertEqual(self.images(), before)
                incoming = json.loads((out / "incoming.json").read_bytes())
                self.assertEqual(set(incoming["paths"]), set(accounting.LIVE))
                for path, entry in incoming["paths"].items():
                    self.assertEqual(accounting.L.bind(out, entry), self.finals()[path])
                self.assertEqual(json.loads((out / "failure.json").read_bytes())["status"],
                                 "LIVE_HISTORY_ACCOUNTING_FAILED")
        self.process.assert_not_called()

    def test_one_catalog_render_accounts_all_outputs_and_exact_serialized_size(self):
        state = accounting.capture_catalog(
            self.repo, self.directory / "catalog", self.base)
        old_map = state["map"]
        rendered = self.rendered(len(old_map))
        def render(args, **kwargs):
            self.assertEqual(args, [sys.executable, "-B", "tools/research_catalog.py", "--write"])
            self.assertEqual(kwargs["timeout"], 1500)
            kwargs["stdout"].write(b"synthetic catalog render\n")
            for name, raw in rendered.items():
                self.put(name, raw)
            return subprocess.CompletedProcess(args, 0)
        self.process.side_effect = render
        args = [sys.executable, "-B", "tools/research_catalog.py", "--write"]
        result = accounting.run_catalog(
            state, args, self.directory / "catalog.log", timeout=1500)
        self.assertEqual(result.returncode, 0)
        accounting.account_catalog(state)
        final_map = (self.repo / accounting.MAP).read_bytes()
        final_csv = (self.repo / accounting.CSV_PATH).read_bytes()
        self.assertEqual(accounting.csv_size_cell(
            final_csv, self.fields, accounting.MAP)[0], len(final_map))
        view = self.reader()
        for name in accounting.OUTPUTS:
            old = accounting.S.LEGACY_PATH if name == accounting.S.SOURCE_PATH else name
            self.assertEqual(view.read_before(old), self.originals[old])
        for name in accounting.OUTPUTS[1:]:
            self.assertEqual((self.repo / name).read_bytes(), rendered[name])
        for name in accounting.LIVE:
            self.assertEqual((self.repo / name).read_bytes(), self.initial[name])
        receipt = json.loads((state["out"] / "map-size-composition.json").read_bytes())
        self.assertEqual(receipt["catalog_invocations"], 1)
        self.assertLessEqual(len(receipt["attempts"]), 3)
        self.assertTrue(receipt["other_thirteen_outputs_unchanged"])
        inverse = json.loads((state["out"] / "map-splices-and-inverse.json").read_bytes())["inverse"]
        self.assertEqual(accounting.replay(final_map, inverse, accounting.L), old_map)
        with self.assertRaises(ValueError):
            accounting.run_catalog(state, args, self.directory / "retry.log", timeout=1500)
        self.assertEqual(self.process.call_count, 1)

    def test_failed_or_timed_out_render_retains_partial_bytes_without_accounting(self):
        args = [sys.executable, "-B", "tools/research_catalog.py", "--write"]
        for number, timeout in enumerate((False, True)):
            with self.subTest(timeout=timeout):
                self.reset_fixture()
                state = accounting.capture_catalog(
                    self.repo, self.directory / ("render-failure-" + str(number)), self.base)
                partial = b"partial generated result\n"
                def render(command, **kwargs):
                    self.put(accounting.OUTPUTS[1], partial)
                    kwargs["stdout"].write(b"original failure output\n")
                    if timeout:
                        raise subprocess.TimeoutExpired(command, 1500)
                    return subprocess.CompletedProcess(command, 17)
                self.process.side_effect = render
                log = self.directory / ("failed-" + str(number) + ".log")
                if timeout:
                    with self.assertRaises(subprocess.TimeoutExpired):
                        accounting.run_catalog(state, args, log, timeout=1500)
                    label = "after-failed-render-observed"
                else:
                    self.assertEqual(accounting.run_catalog(
                        state, args, log, timeout=1500).returncode, 17)
                    label = "after-render-observed"
                with self.assertRaises(ValueError):
                    accounting.account_catalog(state)
                self.assertEqual((self.repo / accounting.MAP).read_bytes(), state["map"])
                self.assertEqual(log.read_bytes(), b"original failure output\n")
                observed = json.loads((state["out"] / (label + ".json")).read_bytes())
                record = observed["records"][accounting.OUTPUTS[1]]
                self.assertEqual(self.read_image(state["out"], record), partial)
                self.assertFalse((state["out"] / "transaction.json").exists())
        self.assertEqual(self.process.call_count, 2)
        shutil.rmtree(self.repo)
        self.assertEqual(self.read_image(state["out"], record), partial)

    def test_partial_application_keeps_exact_prepared_and_observed_images(self):
        state = accounting.capture(
            self.repo, self.directory / "partial-application", self.base, live=True)
        result = accounting.compose(state, self.finals())
        names = tuple(accounting.LIVE)
        real_replace = os.replace
        calls = []
        def replace(source, target):
            calls.append(Path(target))
            if len(calls) == 2:
                raise OSError("injected second-file write failure")
            return real_replace(source, target)
        with mock.patch.object(accounting.os, "replace", side_effect=replace):
            with self.assertRaisesRegex(OSError, "injected second-file"):
                accounting.apply_result(state, result, {
                    name: self.initial[name] for name in accounting.LIVE})
        self.assertEqual((self.repo / names[0]).read_bytes(), self.finals()[names[0]])
        self.assertEqual((self.repo / names[1]).read_bytes(), self.initial[names[1]])
        self.assertEqual((self.repo / accounting.MAP).read_bytes(), state["map"])
        failure = json.loads((state["out"] / "failure.json").read_bytes())
        self.assertEqual(failure["changed_paths"], [names[0]])
        transaction = json.loads((state["out"] / "transaction.json").read_bytes())
        observed = json.loads(
            (state["out"] / "failed-application-observed.json").read_bytes())
        self.assertEqual(self.read_image(state["out"], observed["records"][names[0]]),
                         self.finals()[names[0]])
        self.assertEqual(self.read_image(state["out"], observed["records"][names[1]]),
                         self.initial[names[1]])
        for name in accounting.LIVE:
            self.assertEqual(self.read_image(
                state["out"], transaction["images"][name]["prepared"]), self.finals()[name])
        self.assertEqual(list(self.repo.rglob(".p196-accounting-*")), [])
        shutil.rmtree(self.repo)
        self.assertEqual(self.read_image(
            state["out"], transaction["images"][accounting.MAP]["before"]), state["map"])
        self.process.assert_not_called()

    def test_index_and_payload_races_refuse_writes_but_keep_transaction_inputs(self):
        for number, change in enumerate(("index", "payload")):
            with self.subTest(change=change):
                self.reset_fixture()
                state = accounting.capture(
                    self.repo, self.directory / ("race-" + str(number)), self.base, live=True)
                result = accounting.compose(state, self.finals())
                if change == "index":
                    self.index += b"100644 " + b"b" * 40 + b" 0\tunrelated.txt\0"
                else:
                    self.put(next(iter(accounting.LIVE)), b"concurrent input\n")
                before = self.images()
                with mock.patch.object(accounting.os, "replace") as replace:
                    with self.assertRaises(ValueError):
                        accounting.apply_result(state, result, {
                            name: self.initial[name] for name in accounting.LIVE})
                replace.assert_not_called()
                self.assertEqual(self.images(), before)
                self.assertTrue((state["out"] / "transaction.json").is_file())
                self.assertTrue((state["out"] / "failed-application-observed.json").is_file())
        self.process.assert_not_called()

    def test_catalog_rejects_changed_map_or_noncanonical_binding_row(self):
        args = [sys.executable, "-B", "tools/research_catalog.py", "--write"]
        for number, change in enumerate(("map", "csv-sha")):
            with self.subTest(change=change):
                self.reset_fixture()
                state = accounting.capture_catalog(
                    self.repo, self.directory / ("catalog-reject-" + str(number)), self.base)
                generated = self.rendered(len(state["map"]))
                if change == "csv-sha":
                    rows = list(csv.DictReader(io.StringIO(
                        generated[accounting.CSV_PATH].decode())))
                    next(row for row in rows if row["path"] == accounting.MAP)["sha256"] = "f" * 64
                    stream = io.StringIO(newline="")
                    writer = csv.DictWriter(stream, fieldnames=self.fields, lineterminator="\n")
                    writer.writeheader()
                    writer.writerows(rows)
                    generated[accounting.CSV_PATH] = stream.getvalue().encode()
                def render(command, **kwargs):
                    for name, raw in generated.items():
                        self.put(name, raw)
                    if change == "map":
                        self.put(accounting.MAP, state["map"] + b" ")
                    return subprocess.CompletedProcess(command, 0)
                self.process.side_effect = render
                accounting.run_catalog(
                    state, args, self.directory / ("reject-" + str(number) + ".log"), timeout=1500)
                before = self.images()
                with self.assertRaises(ValueError):
                    accounting.account_catalog(state)
                self.assertEqual(self.images(), before)
                self.assertTrue((state["out"] / "catalog-accounting-failure.json").is_file())
                self.assertFalse((state["out"] / "receipt.json").exists())
        self.assertEqual(self.process.call_count, 2)

    def test_handler_orders_accounting_before_later_gates_and_preserves_failure(self):
        for number, code in enumerate((0, 17)):
            with self.subTest(returncode=code):
                evidence = self.directory / ("handler-" + str(number))
                evidence.mkdir()
                events = []
                state = object()
                def capture(*args, **kwargs):
                    events.append("capture")
                    return state
                def render(received, args, log, **kwargs):
                    self.assertIs(received, state)
                    events.append("render")
                    return subprocess.CompletedProcess(args, code)
                def account(received):
                    self.assertIs(received, state)
                    events.append("account")
                def later(args, **kwargs):
                    events.append("later")
                    return subprocess.CompletedProcess(args, 0)
                self.process.reset_mock()
                self.process.side_effect = later
                with mock.patch.object(accounting, "capture_catalog", side_effect=capture), \
                        mock.patch.object(accounting, "run_catalog", side_effect=render), \
                        mock.patch.object(accounting, "account_catalog", side_effect=account):
                    if code:
                        with self.assertRaises(reconcile.Refusal):
                            reconcile.run_gates(self.repo, evidence, self.base)
                    else:
                        reconcile.run_gates(self.repo, evidence, self.base)
                gates = json.loads((evidence / "gates.json").read_bytes())["gates"]
                self.assertEqual(gates[0]["returncode"], code)
                if code:
                    self.assertEqual(events, ["capture", "render"])
                    self.process.assert_not_called()
                    self.assertEqual(len(gates), 1)
                else:
                    self.assertEqual(events[:3], ["capture", "render", "account"])
                    self.assertEqual(events[3:], ["later"] * 6)
                    self.assertEqual(len(gates), 7)



    def test_evidence_writer_failure_before_and_after_capture_requires_retention(self):
        cases = ("incoming/00.bin", "sources/00.prior", "transaction/00.prepared")
        real_open = Path.open
        for number, suffix in enumerate(cases):
            with self.subTest(suffix=suffix):
                self.reset_fixture()
                evidence = self.directory / ("writer-failure-" + str(number))
                evidence.mkdir()
                custody = accounting.Custody(self.repo, evidence, self.base)
                primary = OSError("injected required evidence write failure")
                def broken_open(path, *args, **kwargs):
                    mode = args[0] if args else kwargs.get("mode", "r")
                    if mode == "xb" and path.as_posix().endswith(suffix):
                        raise primary
                    return real_open(path, *args, **kwargs)
                before = self.images()
                with mock.patch.object(Path, "open", new=broken_open):
                    with self.assertRaises(OSError) as caught:
                        accounting.update_history(
                            self.repo, evidence / "history", self.base, self.finals(),
                            custody=custody)
                self.assertIs(caught.exception, primary)
                self.assertEqual(self.images(), before)
                self.assertEqual(len(custody.states), 1 if suffix.startswith("transaction") else 0)
                decision = accounting.cleanup_decision(custody)
                self.assertFalse(decision["complete"])
                self.assertEqual(decision["worktree"], str(self.repo))
                self.assertTrue(self.repo.is_dir())
                self.assertTrue(any(item["error"] == str(primary)
                                    for item in decision["failures"]))
        self.process.assert_not_called()

    def test_primary_failures_survive_failed_partial_output_capture(self):
        real_open, real_replace = Path.open, os.replace
        evidence = self.directory / "partial-custody-failure"
        evidence.mkdir()
        custody = accounting.Custody(self.repo, evidence, self.base)
        state = accounting.capture(
            self.repo, evidence / "history", self.base, live=True, custody=custody)
        result = accounting.compose(state, self.finals())
        primary = OSError("original second owned-file replacement failed")
        replacements = []
        def replace(source, target):
            replacements.append(Path(target))
            if len(replacements) == 2:
                raise primary
            return real_replace(source, target)
        def failed_image_open(path, *args, **kwargs):
            mode = args[0] if args else kwargs.get("mode", "r")
            if mode == "xb" and "failed-application-observed" in path.as_posix():
                raise OSError("secondary observation writer failed")
            return real_open(path, *args, **kwargs)
        with mock.patch.object(accounting.os, "replace", side_effect=replace), \
                mock.patch.object(Path, "open", new=failed_image_open):
            with self.assertRaises(OSError) as caught:
                accounting.apply_result(state, result, {
                    name: self.initial[name] for name in accounting.LIVE})
        self.assertIs(caught.exception, primary)
        first, second = accounting.LIVE
        self.assertEqual((self.repo / first).read_bytes(), self.finals()[first])
        self.assertEqual((self.repo / second).read_bytes(), self.initial[second])
        decision = accounting.cleanup_decision(custody)
        self.assertFalse(decision["complete"])
        self.assertTrue(self.repo.is_dir())
        self.assertTrue(any("secondary observation writer failed" in item["error"]
                            for item in decision["failures"]))
        args = [sys.executable, "-B", "tools/research_catalog.py", "--write"]
        for number, outcome in enumerate(("nonzero", "timeout", "success")):
            with self.subTest(outcome=outcome):
                self.reset_fixture()
                evidence = self.directory / ("render-custody-failure-" + str(number))
                evidence.mkdir()
                custody = accounting.Custody(self.repo, evidence, self.base)
                state = accounting.capture_catalog(
                    self.repo, evidence / "catalog", self.base, custody=custody)
                timeout_error = subprocess.TimeoutExpired(args, 1500)
                partial = b"actual incomplete catalog output\n"
                def render(command, **kwargs):
                    self.put(accounting.OUTPUTS[1], partial)
                    kwargs["stdout"].write(b"original catalog diagnostic\n")
                    if outcome == "timeout":
                        raise timeout_error
                    return subprocess.CompletedProcess(command, 17 if outcome == "nonzero" else 0)
                def failed_render_open(path, *open_args, **kwargs):
                    mode = open_args[0] if open_args else kwargs.get("mode", "r")
                    if mode == "xb" and any(
                            marker in path.as_posix()
                            for marker in ("after-render-observed", "after-failed-render-observed")):
                        raise OSError("secondary render observation writer failed")
                    return real_open(path, *open_args, **kwargs)
                self.process.side_effect = render
                with mock.patch.object(Path, "open", new=failed_render_open):
                    if outcome == "timeout":
                        with self.assertRaises(subprocess.TimeoutExpired) as caught:
                            accounting.run_catalog(
                                state, args, evidence / "catalog.log", timeout=1500)
                        self.assertIs(caught.exception, timeout_error)
                    elif outcome == "nonzero":
                        completed = accounting.run_catalog(
                            state, args, evidence / "catalog.log", timeout=1500)
                        self.assertEqual(completed.returncode, 17)
                    else:
                        with self.assertRaises((OSError, ValueError)):
                            accounting.run_catalog(
                                state, args, evidence / "catalog.log", timeout=1500)
                decision = accounting.cleanup_decision(custody)
                self.assertFalse(decision["complete"])
                self.assertEqual((self.repo / accounting.OUTPUTS[1]).read_bytes(), partial)
                recorded = decision["catalog_commands"][-1]
                self.assertEqual(recorded["returncode"],
                                 None if outcome == "timeout" else 17 if outcome == "nonzero" else 0)
                if outcome == "timeout":
                    self.assertEqual(recorded["error_type"], "TimeoutExpired")
                self.assertTrue(self.repo.is_dir())
        self.reset_fixture()
        evidence = self.directory / "accounting-custody-failure"
        evidence.mkdir()
        custody = accounting.Custody(self.repo, evidence, self.base)
        state = accounting.capture_catalog(
            self.repo, evidence / "catalog", self.base, custody=custody)
        generated = self.rendered(len(state["map"]))
        generated[accounting.CSV_PATH] = generated[accounting.CSV_PATH].replace(
            b",migration-input-binding-metadata,", b",incorrect-classification,")
        self.assertNotEqual(generated[accounting.CSV_PATH],
                            self.rendered(len(state["map"]))[accounting.CSV_PATH])
        def successful_render(command, **kwargs):
            for name, raw in generated.items():
                self.put(name, raw)
            return subprocess.CompletedProcess(command, 0)
        self.process.side_effect = successful_render
        accounting.run_catalog(state, args, evidence / "catalog.log", timeout=1500)
        def failed_accounting_open(path, *open_args, **kwargs):
            mode = open_args[0] if open_args else kwargs.get("mode", "r")
            if mode == "xb" and "failed-catalog-accounting-observed" in path.as_posix():
                raise OSError("secondary accounting observation writer failed")
            return real_open(path, *open_args, **kwargs)
        with mock.patch.object(Path, "open", new=failed_accounting_open):
            with self.assertRaisesRegex(ValueError, "Map evidence classification changed"):
                accounting.account_catalog(state)
        self.assertFalse(accounting.cleanup_decision(custody)["complete"])
        self.assertTrue(self.repo.is_dir())

    def test_cleanup_requires_readable_complete_unchanged_custody(self):
        real_open = Path.open
        for number, fault in enumerate(("none", "tamper", "source-coverage", "final-writer", "missing")):
            with self.subTest(fault=fault):
                self.reset_fixture()
                evidence = self.directory / ("cleanup-custody-" + str(number))
                evidence.mkdir()
                custody = accounting.Custody(self.repo, evidence, self.base)
                accounting.update_history(
                    self.repo, evidence / "history", self.base, self.finals(), custody=custody)
                if fault == "tamper":
                    entry = next(iter(custody.entries.values()))
                    (evidence / entry["file"]).write_bytes(b"changed retained image\n")
                elif fault == "source-coverage":
                    self.put("tools/source_coverage.py", b"changed before cleanup\n")
                elif fault == "missing":
                    (self.repo / next(iter(accounting.LIVE))).unlink()
                def final_open(path, *args, **kwargs):
                    mode = args[0] if args else kwargs.get("mode", "r")
                    if fault == "final-writer" and mode == "xb" and path.name == "worktree-custody.json":
                        raise OSError("final custody receipt could not be retained")
                    return real_open(path, *args, **kwargs)
                with mock.patch.object(Path, "open", new=final_open):
                    decision = accounting.cleanup_decision(custody)
                self.assertEqual(decision["complete"], fault == "none")
                self.assertTrue(self.repo.is_dir())
                if fault == "none":
                    receipt = json.loads((evidence / "worktree-custody.json").read_bytes())
                    self.assertEqual(receipt, decision)
                    self.assertGreater(receipt["previous_external_members_verified"], 0)
                else:
                    self.assertEqual(decision["status"], "INCOMPLETE_RETAIN_WORKTREE")
                    self.assertTrue(decision["failures"])
        self.process.assert_not_called()

    def test_handler_keeps_actual_worktree_and_original_error_on_custody_failure(self):
        upload_root = self.directory / "branch-retirement"
        output = upload_root / "catchup-1.json"
        primary = OSError("original history preparation failure")
        calls = []
        def git(*args, **kwargs):
            calls.append(args)
            if args[0] == "show":
                return subprocess.CompletedProcess(args, 0, stdout="{}\n", stderr="")
            if args[:3] == ("worktree", "add", "--detach"):
                Path(args[3]).mkdir(parents=True)
                return subprocess.CompletedProcess(args, 0, stdout="", stderr="")
            self.fail("Unexpected handler Git action: " + repr(args))
        def fail_history(repo, directory, base, payloads, *, custody):
            custody.require_capture(Path(directory) / "accounting")
            actual = Path(repo) / "actual-partial-history.bin"
            actual.write_bytes(b"actual retained worktree bytes\n")
            custody.failed("injected-preimage-writer", OSError("required evidence writer failed"))
            raise primary
        patches = [
            mock.patch.object(reconcile, "check_clean_main", return_value=self.base),
            mock.patch.object(reconcile, "require_no_open_main_prs"),
            mock.patch.object(reconcile, "receipt_heads", return_value={self.base}),
            mock.patch.object(reconcile.retirement, "merged_pr_branch", return_value={"head": self.base}),
            mock.patch.object(reconcile.retirement, "remote_heads", return_value={"main": self.base}),
            mock.patch.object(reconcile, "snapshot_changes", return_value=["synthetic-history-update"]),
            mock.patch.object(reconcile, "reachable", return_value={self.base}),
            mock.patch.object(reconcile, "updated_receipt", return_value={"prepared": True}),
            mock.patch.object(reconcile, "history_document", return_value="prepared history\n"),
            mock.patch.object(reconcile, "git", side_effect=git),
            mock.patch.object(accounting, "update_history", side_effect=fail_history),
            mock.patch.dict(os.environ, {"RUNNER_TEMP": str(self.directory)}),
        ]
        diagnostics = io.StringIO()
        result = {"status": "started", "safe_retry": False}
        with contextlib.ExitStack() as stack:
            for patch in patches:
                stack.enter_context(patch)
            stack.enter_context(mock.patch.object(sys, "stderr", diagnostics))
            with self.assertRaises(OSError) as caught:
                reconcile.reconcile(
                    apply=True, merged_pr=1, output=output, result=result)
        self.assertIs(caught.exception, primary)
        retained = Path(result["retained_worktree"])
        self.assertTrue(retained.is_dir())
        evidence = Path(result["evidence_directory"])
        self.assertEqual(evidence, upload_root / "catchup-1-evidence")
        self.assertTrue(retained.resolve().is_relative_to(evidence.resolve()))
        actual = retained / "actual-partial-history.bin"
        self.assertTrue(actual.resolve().is_relative_to(upload_root.resolve()))
        self.assertEqual(actual.read_bytes(),
                         b"actual retained worktree bytes\n")
        self.assertFalse(result["worktree_custody"]["complete"])
        self.assertEqual(result["custody_original_error"]["error"], str(primary))
        self.assertTrue(result["custody_failure"])
        self.assertIn(str(retained), diagnostics.getvalue())
        self.assertFalse(any(call[:2] == ("worktree", "remove") for call in calls))
        self.process.assert_not_called()



    def test_removal_failure_keeps_primary_exception_and_uploaded_evidence(self):
        upload_root = self.directory / "branch-retirement"
        for number, outcome in enumerate(("launch-error", "nonzero"), 1):
            with self.subTest(outcome=outcome):
                output = upload_root / ("catchup-" + str(number) + ".json")
                primary = ValueError("original required gate failure")
                launch_error = OSError("injected worktree removal launch failure")
                body = b"actual retained maintenance body\n"
                calls = []
                def git(*args, **kwargs):
                    calls.append(args)
                    if args[0] == "show":
                        return subprocess.CompletedProcess(args, 0, stdout="{}\n", stderr="")
                    if args[:3] == ("worktree", "add", "--detach"):
                        Path(args[3]).mkdir(parents=True)
                        return subprocess.CompletedProcess(args, 0, stdout="", stderr="")
                    if args[:3] == ("worktree", "remove", "--force"):
                        self.assertIs(kwargs.get("check"), False)
                        if outcome == "launch-error":
                            raise launch_error
                        return subprocess.CompletedProcess(
                            args, 7, stdout="", stderr="synthetic removal refusal\n")
                    self.fail("Unexpected handler Git action: " + repr(args))
                def prepare_history(repo, directory, base, payloads, *, custody):
                    actual = Path(repo) / reconcile.HISTORY
                    actual.parent.mkdir(parents=True)
                    actual.write_bytes(body)
                    directory = Path(directory)
                    directory.mkdir(parents=True)
                    (directory / "retained-history-image.bin").write_bytes(body)
                def complete_custody(custody):
                    image = custody.evidence / "history-accounting" / "retained-history-image.bin"
                    self.assertEqual(image.read_bytes(), body)
                    self.assertEqual((custody.repo / reconcile.HISTORY).read_bytes(), body)
                    return {"status": "VERIFIED_COMPLETE_CUSTODY", "complete": True,
                            "worktree": str(custody.repo), "failures": []}
                patches = [
                    mock.patch.object(reconcile, "check_clean_main", return_value=self.base),
                    mock.patch.object(reconcile, "require_no_open_main_prs"),
                    mock.patch.object(reconcile, "receipt_heads", return_value={self.base}),
                    mock.patch.object(reconcile.retirement, "merged_pr_branch",
                                      return_value={"head": self.base}),
                    mock.patch.object(reconcile.retirement, "remote_heads",
                                      return_value={"main": self.base}),
                    mock.patch.object(reconcile, "snapshot_changes",
                                      return_value=["synthetic-history-update"]),
                    mock.patch.object(reconcile, "reachable", return_value={self.base}),
                    mock.patch.object(reconcile, "updated_receipt", return_value={"prepared": True}),
                    mock.patch.object(reconcile, "history_document", return_value="prepared history\n"),
                    mock.patch.object(reconcile, "git", side_effect=git),
                    mock.patch.object(accounting, "update_history", side_effect=prepare_history),
                    mock.patch.object(reconcile, "run_gates", side_effect=primary),
                    mock.patch.object(accounting, "cleanup_decision", side_effect=complete_custody),
                    mock.patch.dict(os.environ, {"RUNNER_TEMP": str(self.directory)}),
                ]
                diagnostics = io.StringIO()
                result = {"status": "started", "safe_retry": False}
                with contextlib.ExitStack() as stack:
                    for patch in patches:
                        stack.enter_context(patch)
                    stack.enter_context(mock.patch.object(sys, "stderr", diagnostics))
                    with self.assertRaises(ValueError) as caught:
                        reconcile.reconcile(
                            apply=True, merged_pr=1, output=output, result=result)
                self.assertIs(caught.exception, primary)
                retained = Path(result["retained_worktree"])
                evidence = Path(result["evidence_directory"])
                self.assertTrue(retained.is_dir())
                self.assertTrue(retained.resolve().is_relative_to(evidence.resolve()))
                self.assertTrue(retained.resolve().is_relative_to(upload_root.resolve()))
                self.assertEqual((retained / reconcile.HISTORY).read_bytes(), body)
                image = evidence / "history-accounting" / "retained-history-image.bin"
                self.assertEqual(image.read_bytes(), body)
                self.assertTrue(image.resolve().is_relative_to(upload_root.resolve()))
                self.assertIs(result["worktree_custody"]["complete"], True)
                self.assertEqual(result["custody_failure"], [])
                self.assertEqual(result["custody_original_error"]["error"], str(primary))
                removal = result["worktree_cleanup_failure"]
                self.assertEqual(removal["phase"], "worktree-remove")
                if outcome == "launch-error":
                    self.assertEqual(removal["kind"], "exception")
                    self.assertEqual(removal["error_type"], "OSError")
                    self.assertEqual(removal["error"], str(launch_error))
                else:
                    self.assertEqual(removal["kind"], "nonzero-exit")
                    self.assertEqual(removal["returncode"], 7)
                self.assertEqual(sum(call[:2] == ("worktree", "remove") for call in calls), 1)
                self.assertFalse(result["safe_retry"])
                self.assertIn(str(retained), diagnostics.getvalue())
                self.assertIn("worktree_cleanup_failure", diagnostics.getvalue())
                self.assertIn(str(primary), diagnostics.getvalue())
        self.process.assert_not_called()


    def prepare_first_source_encoding(self):
        old,new = accounting.S.LEGACY_PATH,accounting.S.SOURCE_PATH
        self.document["moves"] = [row for row in self.document["moves"] if row["old_path"] != old]
        self.document["edits"] = [row for row in self.document["edits"] if row["path"] != new]
        (self.repo / new).unlink()
        self.initial.pop(new)
        self.initial[old] = self.originals[old]
        self.reset_fixture()

    def test_first_source_encoding_preserves_original_map_and_payload(self):
        self.prepare_first_source_encoding()
        state=accounting.capture_catalog(self.repo,self.directory/"first-source",self.base)
        original_map=state["map"]
        rendered=self.rendered(len(original_map))
        def render(command,**kwargs):
            for name,body in rendered.items():
                self.put(name,body)
            (self.repo/accounting.S.LEGACY_PATH).unlink()
            return subprocess.CompletedProcess(command,0)
        self.process.side_effect=render
        accounting.run_catalog(state,[sys.executable,"-B","tools/research_catalog.py","--write"],
                               self.directory/"first-source.log",timeout=1500)
        accounting.account_catalog(state)
        final=(self.repo/accounting.MAP).read_bytes()
        document=json.loads(final)
        move=next(row for row in document["moves"] if row["old_path"]==accounting.S.LEGACY_PATH)
        self.assertEqual(move["new_path"],accounting.S.SOURCE_PATH)
        self.assertEqual(move["catalog_source_encoding"],accounting.S.TRANSITION)
        self.assertFalse((self.repo/accounting.S.LEGACY_PATH).exists())
        self.assertEqual(self.reader().read_before(accounting.S.LEGACY_PATH),
                         self.originals[accounting.S.LEGACY_PATH])
        evidence=json.loads((state["out"]/"map-splices-and-inverse.json").read_bytes())
        self.assertTrue(evidence["source_catalog_move_append"]["whole_named_move_and_map_inverse"])
        self.assertEqual(accounting.replay(final,evidence["inverse"],accounting.L),original_map)
        self.assertEqual(self.process.call_count,1)

    def test_first_source_encoding_refuses_changed_preimage_or_occupied_destination(self):
        self.prepare_first_source_encoding()
        old,new=accounting.S.LEGACY_PATH,accounting.S.SOURCE_PATH
        self.put(old,b"wrong original source")
        self.seal_index()
        with self.assertRaises(ValueError):
            accounting.capture_catalog(self.repo,self.directory/"wrong-first-source",self.base)
        self.put(old,self.originals[old]);self.seal_index()
        self.put(new,self.source_gzip(b"occupied"))
        with self.assertRaises(ValueError):
            accounting.capture_catalog(self.repo,self.directory/"occupied-first-source",self.base)

    def test_first_source_append_does_not_broaden_the_literal_writer(self):
        self.prepare_first_source_encoding()
        state=accounting.capture_catalog(self.repo,self.directory/"first-source-composition",self.base)
        result=accounting.compose(state,self.rendered(len(state["map"])))
        reader=accounting.OverlayFiles(accounting.L,result["files"])
        with self.assertRaisesRegex(ValueError,"Selected replacement record absent"):
            accounting.B.update(state["map"],result["overlay"],state["out"],reader)
        decoded=json.loads(result["map"])
        original=json.loads(state["map"])
        self.assertEqual(decoded["moves"][:-1],original["moves"])
        self.assertEqual(decoded["new_files"],original["new_files"])
        self.assertEqual(accounting.replay(result["map"],result["evidence"]["inverse"],accounting.L),
                         state["map"])

    def test_named_first_source_append_refuses_other_source_or_extra_move(self):
        self.prepare_first_source_encoding()
        state=accounting.capture_catalog(self.repo,self.directory/"first-source-refusal",self.base)
        result=accounting.compose(state,self.rendered(len(state["map"])))
        for fault in ("source","duplicate"):
            overlay=copy.deepcopy(result["overlay"])
            operation=next(row for row in overlay["operations"]
                           if row["operation"]=="append" and row["collection"]=="moves")
            if fault=="source":
                operation["selector"]={"old_path":"docs/unselected.json"}
            else:
                overlay["operations"].append(copy.deepcopy(operation))
            with self.subTest(fault=fault),self.assertRaises(ValueError):
                accounting.update_catalog_map(state["map"],overlay,state["out"],
                                              accounting.OverlayFiles(accounting.L,result["files"]))


if __name__ == "__main__":
    unittest.main()
