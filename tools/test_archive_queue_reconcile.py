#!/usr/bin/env python3
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import stat
import unittest
from unittest.mock import patch
import urllib.error
import zipfile

import archive_queue_reconcile as queue


def runs():
    return {key: {"id": key, "head_sha": value[0], "path": value[1],
                  "head_branch": value[2], "run_attempt": 1,
                  "repository": {"full_name": queue.REPOSITORY},
                  "status": "in_progress", "conclusion": None}
            for key, value in queue.EXPECTED.items()}


def jobs():
    return {queue.SERIAL_RUN: [
        {"id": 1, "name": "Verify K8C010", "status": "queued"},
        {"id": 2, "name": "Verify K7C011", "status": "in_progress"},
        {"id": 3, "name": "Verify K7C014", "status": "queued"}],
        queue.PILOT_RUN: [{"id": 4, "name": "Pilot high-memory package K8C010", "status": "in_progress"}],
        queue.PENDING_RUN: []}


class QueueDecisionTests(unittest.TestCase):
    def setUp(self):
        self.runs = runs()
        self.jobs = jobs()
        self.equal = dict.fromkeys(queue.EXPECTED, True)

    def reasons(self, accepted=False):
        return queue.cancellation_reasons(self.runs, self.jobs, self.equal, accepted)

    def test_unstarted_source_identical_whole_queue_is_redundant(self):
        self.assertIn(queue.PENDING_RUN, self.reasons())

    def test_active_work_in_pending_target_is_not_cancelled(self):
        self.jobs[queue.PENDING_RUN] = [{"status": "in_progress"}]
        self.assertNotIn(queue.PENDING_RUN, self.reasons())

    def test_unrelated_useful_matrix_runs_until_duplicate_is_next(self):
        self.assertNotIn(queue.SERIAL_RUN, self.reasons())
        self.jobs[queue.SERIAL_RUN].pop()
        self.assertIn(queue.SERIAL_RUN, self.reasons())

    def test_serial_can_continue_when_old_pilot_failed(self):
        self.runs[queue.PILOT_RUN].update(status="completed", conclusion="failure")
        self.jobs[queue.SERIAL_RUN].pop()
        self.assertNotIn(queue.SERIAL_RUN, self.reasons())

    def test_accepted_pilot_stops_old_follow_on_matrix(self):
        self.assertIn(queue.PILOT_RUN, self.reasons(accepted=True))

    def test_running_duplicate_is_flagged_immediately(self):
        self.jobs[queue.SERIAL_RUN][0]["status"] = "in_progress"
        self.assertIn(queue.SERIAL_RUN, self.reasons())

    def test_completed_serial_is_never_cancelled(self):
        self.runs[queue.SERIAL_RUN]["status"] = "completed"
        self.jobs[queue.SERIAL_RUN].pop()
        self.assertNotIn(queue.SERIAL_RUN, self.reasons())

    def test_changed_consumed_inputs_prevent_all_cancellations(self):
        self.equal = dict.fromkeys(queue.EXPECTED, False)
        self.assertEqual(self.reasons(accepted=True), {})

    def test_wrong_head_fails_before_decision(self):
        self.runs[queue.SERIAL_RUN]["head_sha"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "binding"):
            self.reasons()

    def test_wrong_resource_id_fails_before_decision(self):
        self.runs[queue.SERIAL_RUN]["id"] = 99
        with self.assertRaisesRegex(ValueError, "binding"):
            self.reasons()

    def test_unknown_run_is_outside_allowlist(self):
        self.runs[7] = copy.deepcopy(self.runs[queue.SERIAL_RUN])
        with self.assertRaisesRegex(ValueError, "allowlist"):
            self.reasons()

    def test_source_equivalence_requires_complete_exact_result(self):
        self.assertFalse(queue.source_equivalent({"should_verify": False}))
        good = {"should_verify": False, "changed_consumed_inputs": [],
                "consumed_file_sha256": {"a": {"current_sha256": "1", "before_sha256": "1"}},
                "consumed_registry_policy": {"allowed_axioms": []},
                "before_registry_policy": {"allowed_axioms": []}}
        self.assertTrue(queue.source_equivalent(good))
        good["should_verify"] = True
        self.assertFalse(queue.source_equivalent(good))


class FreshDecisionTests(unittest.TestCase):
    def reader(self, current_runs, current_jobs):
        def get(path):
            key = int(path.split("/actions/runs/", 1)[1].split("/", 1)[0].split("?", 1)[0])
            if "/jobs" in path:
                return {"total_count": len(current_jobs[key]), "jobs": current_jobs[key]}
            return current_runs[key]
        return get

    def test_pending_job_started_between_observation_and_post(self):
        current_runs, current_jobs = runs(), jobs()
        equal = dict.fromkeys(queue.EXPECTED, True)
        self.assertIn(queue.PENDING_RUN, queue.cancellation_reasons(current_runs, current_jobs, equal))
        current_jobs[queue.PENDING_RUN] = [{"status": "in_progress"}]
        checked = queue.fresh_cancellation_decision(queue.PENDING_RUN, equal, lambda: False,
                                                   self.reader(current_runs, current_jobs))
        self.assertFalse(checked["eligible"])

    def test_pilot_failed_between_observation_and_post(self):
        current_runs, current_jobs = runs(), jobs()
        equal = dict.fromkeys(queue.EXPECTED, True)
        current_jobs[queue.SERIAL_RUN].pop()
        self.assertIn(queue.SERIAL_RUN, queue.cancellation_reasons(current_runs, current_jobs, equal))
        current_runs[queue.PILOT_RUN].update(status="completed", conclusion="failure")
        checked = queue.fresh_cancellation_decision(queue.SERIAL_RUN, equal, lambda: False,
                                                   self.reader(current_runs, current_jobs))
        self.assertFalse(checked["eligible"])
        self.assertEqual(set(checked["jobs"]), {str(key) for key in queue.EXPECTED})

    def test_new_accepted_pilot_is_obtained_from_validation_callback(self):
        current_runs, current_jobs = runs(), jobs()
        equal = dict.fromkeys(queue.EXPECTED, True)
        calls = []
        def accepted():
            calls.append("canonical-validation")
            return True
        checked = queue.fresh_cancellation_decision(queue.PILOT_RUN, equal, accepted,
                                                   self.reader(current_runs, current_jobs))
        self.assertTrue(checked["eligible"])
        self.assertEqual(calls, ["canonical-validation"])


class ArtifactTests(unittest.TestCase):
    def zipped(self, entries):
        output = io.BytesIO()
        with zipfile.ZipFile(output, "w") as archive:
            for name, data in entries:
                archive.writestr(name, data)
        return output.getvalue()

    def test_member_paths_are_not_extracted(self):
        with self.assertRaisesRegex(ValueError, "Unsafe"):
            queue.members(self.zipped([("../receipt.json", b"{}")]))

    def test_duplicate_member_names_rejected(self):
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            queue.members(self.zipped([("receipt.json", b"a"), ("receipt.json", b"b")]))

    def test_symlink_member_rejected(self):
        output = io.BytesIO()
        with zipfile.ZipFile(output, "w") as archive:
            item = zipfile.ZipInfo("receipt.json")
            item.create_system = 3
            item.external_attr = (stat.S_IFLNK | 0o777) << 16
            archive.writestr(item, "target")
        with self.assertRaisesRegex(ValueError, "Unsafe"):
            queue.members(output.getvalue())

    def test_plain_members_preserve_original_bytes(self):
        raw = b"\x00\xff\r\n"
        self.assertEqual(queue.members(self.zipped([("verification.log", raw)])),
                         {"verification.log": raw})

    def test_artifact_parent_and_head_are_required(self):
        run = runs()[queue.SERIAL_RUN]
        artifact = {"workflow_run": {"id": run["id"], "head_sha": run["head_sha"],
                                    "head_branch": run["head_branch"]}}
        queue.artifact_binding(artifact, run)
        artifact["workflow_run"]["head_sha"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "binding"):
            queue.artifact_binding(artifact, run)

    def test_download_does_not_forward_auth_to_storage(self):
        raw = b"exact artifact bytes"
        artifact = {"id": 1, "expired": False, "size_in_bytes": len(raw),
                    "digest": "sha256:" + hashlib.sha256(raw).hexdigest()}
        response = io.BytesIO(raw)
        redirect = urllib.error.HTTPError("https://api.github.com/example", 302, "Found",
                                         {"Location": "https://storage.example/artifact"}, None)
        with patch.dict(os.environ, {"GH_TOKEN": "unit-test-token"}), \
                patch("urllib.request.build_opener") as opener, \
                patch("urllib.request.urlopen", return_value=response) as plain:
            opener.return_value.open.side_effect = redirect
            self.assertEqual(queue.artifact_bytes(artifact), raw)
            self.assertEqual(plain.call_args.args[0], "https://storage.example/artifact")
            request = opener.return_value.open.call_args.args[0]
            self.assertEqual(request.get_header("Authorization"), "Bearer unit-test-token")

    def test_failed_local_mirror_is_retried_without_claiming_first_success(self):
        import tempfile
        raw = self.zipped([("receipt.json", b"{}")])
        run = runs()[queue.SERIAL_RUN]
        artifact = {"id": 1, "name": "archive-package-K7C004", "expired": False,
                    "size_in_bytes": len(raw), "digest": "sha256:" + hashlib.sha256(raw).hexdigest(),
                    "workflow_run": {"id": run["id"], "head_sha": run["head_sha"], "head_branch": run["head_branch"]}}
        retained = {}
        with tempfile.TemporaryDirectory() as directory, patch.object(queue, "artifact_bytes", side_effect=[OSError("temporary"), raw]):
            queue.preserve(run, [artifact], Path(directory), retained)
            self.assertNotIn("local_path", retained["1"])
            self.assertIn("unavailable", retained["1"]["retention_scope"])
            queue.preserve(run, [artifact], Path(directory), retained)
            self.assertEqual(retained["1"]["mirror_attempts"], 2)
            self.assertEqual((Path(directory) / retained["1"]["local_path"]).read_bytes(), raw)

    def test_conditional_304_reuses_exact_prior_json(self):
        class Response(io.BytesIO):
            headers = {"ETag": '"exact-version"'}
        response = Response(b'{"id":1}')
        unchanged = urllib.error.HTTPError("https://api.github.com/example", 304, "Not Modified", {}, None)
        with patch.dict(os.environ, {"GH_TOKEN": "unit-test-token"}), \
                patch("urllib.request.urlopen", side_effect=[response, unchanged]) as get:
            reader = queue.CachedGitHubReader()
            self.assertEqual(reader("/example"), {"id": 1})
            self.assertEqual(reader("/example"), {"id": 1})
            self.assertEqual(get.call_args.args[0].get_header("If-none-match"), '"exact-version"')


if __name__ == "__main__":
    unittest.main()
