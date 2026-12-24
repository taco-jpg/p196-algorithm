"""Exact owner/zero-job cancellation guards; no network or mutation."""
import copy
import importlib.util
from pathlib import Path
import unittest

path = Path(__file__).with_name("cancel_waiting_publication.py")
spec = importlib.util.spec_from_file_location("cancel_guard", path)
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)


class CancellationTests(unittest.TestCase):
    def rows(self):
        return ({"id": M.OLD_RUN, "head_sha": M.OLD_SOURCE, "head_branch": M.OLD_BRANCH,
                 "event": "push", "workflow_id": M.OLD_WORKFLOW, "run_attempt": 1,
                 "status": "pending", "conclusion": None}, {"total_count": 0, "jobs": []})

    def test_exact_waiting_and_cancelled_observations(self):
        run, jobs = self.rows()
        M.validate_origin(run, jobs)
        self.assertFalse(M.cancelled_without_jobs(run, jobs))
        run.update(status="completed", conclusion="cancelled")
        self.assertTrue(M.cancelled_without_jobs(run, jobs))
        run["conclusion"] = "success"
        self.assertFalse(M.cancelled_without_jobs(run, jobs))

    def test_other_owner_source_attempt_or_event_is_rejected(self):
        run, jobs = self.rows()
        for key, value in (("id", M.OLD_RUN + 1), ("head_sha", "0" * 40),
                           ("head_branch", "main"), ("event", "workflow_run"),
                           ("workflow_id", M.OLD_WORKFLOW + 1), ("run_attempt", 2)):
            bad = copy.deepcopy(run)
            bad[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                M.validate_origin(bad, jobs)

    def test_any_complete_job_inventory_prevents_replacement(self):
        run, jobs = self.rows()
        for bad in ({"total_count": 1, "jobs": []},
                    {"total_count": 0, "jobs": [{"id": 1}]},
                    {"total_count": 1, "jobs": [{"id": 1}]}):
            with self.subTest(jobs=bad), self.assertRaises(ValueError):
                M.validate_origin(run, bad)


if __name__ == "__main__":
    unittest.main()
