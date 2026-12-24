"""Scheduling guards for archived packages; these tests do not run Lean."""
import unittest
from unittest.mock import patch

import archive_continuation_plan as planner


def job(package, status="completed", conclusion="failure"):
    return {"name": "Verify " + package, "status": status, "conclusion": conclusion}


def run(identifier, workflow, status="in_progress"):
    return {"id": identifier, "path": ".github/workflows/" + workflow,
            "name": workflow, "status": status, "head_sha": "source"}


class SchedulingTests(unittest.TestCase):
    def test_pending_whole_matrix_blocks_every_failed_candidate_without_jobs(self):
        pending = run(51566867541, "verify-archives.yml", "pending")
        result = planner.make_plan([job("K7C004"), job("K7C005")], [pending], {})
        self.assertEqual(result["eligible_packages"], [])
        self.assertEqual(result["blocked_candidates"], ["K7C004", "K7C005"])
        self.assertEqual(set(result["coverage_observations"][0]["reserved_packages"]), set(planner.PACKAGES))

    def test_in_progress_pilot_reserves_future_whole_matrix(self):
        pilot = run(10, "verify-archives.yml")
        result = planner.make_plan([job("K7C004")], [pilot], {10: [job("K8C010", "in_progress", None)]})
        self.assertEqual(result["eligible_packages"], [])

    def test_all_passes_and_pilot_are_excluded_even_if_old_attempt_failed(self):
        failed = [job(p) for p in planner.EXCLUDED_PASSES | {planner.EXCLUDED_PILOT, "K7C004"}]
        result = planner.make_plan(failed, [], {})
        self.assertEqual(result["eligible_packages"], ["K7C004"])
        self.assertEqual(result["maximum_parallel_retries"], 2)

    def test_only_completed_failures_are_eligible(self):
        failures = [job("K7C004", "in_progress", None), job("K7C005", "queued", None),
                    job("K7C006", conclusion="cancelled"), job("K7C009", conclusion="success"),
                    job("K7C010", conclusion="timed_out")]
        self.assertEqual(planner.make_plan(failures, [], {})["eligible_packages"], ["K7C010"])

    def test_materialized_matrix_failure_can_retry_but_running_and_missing_jobs_block(self):
        current = run(10, "organization-archive-parallel.yml", "queued")
        jobs = [job("K7C004"), job("K7C005", "in_progress", None)]
        result = planner.make_plan([job("K7C004"), job("K7C005"), job("K7C006")], [current], {10: jobs})
        self.assertEqual(result["eligible_packages"], ["K7C004"])
        self.assertEqual(result["blocked_candidates"], ["K7C005", "K7C006"])

    def test_unknown_archive_controller_fails_closed(self):
        result = planner.make_plan([job("K7C004")], [run(1, "future-archive-controller.yml", "waiting")], {})
        self.assertEqual(result["eligible_packages"], [])

    def test_read_only_collector_does_not_reserve_builds(self):
        result = planner.make_plan([job("K7C004")], [run(1, "organization-collect-archive-serial.yml")], {})
        self.assertEqual(result["eligible_packages"], ["K7C004"])

    def test_ignore_own_controller_never_ignores_another_pending_run(self):
        runs = [run(10, planner.RETRY_WORKFLOW), run(11, "verify-archives.yml", "pending")]
        self.assertEqual(planner.make_plan([job("K7C004")], runs, {}, 10)["eligible_packages"], [])

    def test_full_pagination_preserves_last_queued_package(self):
        all_rows = [{"id": n} for n in range(101)]
        def getter(path):
            page = int(path.rsplit("page=", 1)[1])
            return {"total_count": 101, "jobs": all_rows[(page-1)*100:page*100]}
        self.assertEqual(planner.pages("/jobs", "jobs", getter), all_rows)

    def test_incomplete_pagination_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "pagination ended"):
            planner.pages("/jobs", "jobs", lambda path: {"total_count": 31, "jobs": [{"id": 1}]})

    def test_live_plan_rejects_wrong_failure_source(self):
        with self.assertRaisesRegex(ValueError, "source identity"):
            planner.live_plan(getter=lambda path: {"head_sha": "wrong"})

    def test_live_plan_reads_every_nonterminal_status(self):
        queried = []
        def getter(path):
            queried.append(path)
            if path == "/actions/runs/" + str(planner.FAILURE_RUN):
                return {"head_sha": planner.FAILURE_HEAD}
            if "/jobs?" in path:
                return {"total_count": 1, "jobs": [job("K7C004")]}
            return {"total_count": 0, "workflow_runs": []}
        self.assertEqual(planner.live_plan(getter=getter)["eligible_packages"], ["K7C004"])
        self.assertTrue(all(any("status=" + status + "&" in query for query in queried)
                            for status in planner.LIVE_STATUSES))


if __name__ == "__main__":
    unittest.main()
