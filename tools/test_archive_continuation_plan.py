"""Scheduling guards for archived packages; these tests do not run Lean."""
import unittest
from unittest.mock import patch

import archive_continuation_plan as planner


def job(package, status="completed", conclusion="failure"):
    return {"id": int(package[-3:]) + 1, "name": "Verify " + package, "status": status, "conclusion": conclusion}


def run(identifier, workflow, status="in_progress"):
    return {"id": identifier, "path": ".github/workflows/" + workflow,
            "name": workflow, "status": status, "head_sha": "source"}


class SchedulingTests(unittest.TestCase):
    def test_current_and_original_serial_names_preserve_identical_live_scope(self):
        observed = [job("K7C004"), job("K7C005", "in_progress", None)]
        for workflow in (planner.RETRY_WORKFLOW, "continue-uncovered-archive-verification.yml"):
            with self.subTest(workflow=workflow):
                occupied = planner.occupied_packages(run(10, workflow, "queued"), observed)
                self.assertNotIn("K7C004", occupied)
                self.assertIn("K7C005", occupied)
                self.assertIn("K7C006", occupied)
                self.assertIn("K8C010", occupied)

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

    def test_duplicate_paginated_identity_is_rejected(self):
        with self.assertRaisesRegex(ValueError,"duplicate"):
            planner.pages("/jobs","jobs",lambda path:{"total_count":2,"jobs":[{"id":1},{"id":1}]})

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

    def test_fresh_accepted_set_excludes_newly_accepted_packages(self):
        result=planner.make_plan([job("K7C004"),job("K8C004")],[],{},accepted={"K7C004"})
        self.assertEqual(result["eligible_packages"],["K8C004"])

    def test_completed_failed_pilot_can_retry_without_live_owner(self):
        result=planner.make_plan([job("K8C010")],[],{},accepted=set())
        self.assertEqual(result["eligible_packages"],["K8C010"])
        self.assertIsNone(result["excluded_pilot"])

    def test_live_first_attempt_is_accounted_even_without_an_earlier_failure(self):
        current=run(planner.FAILURE_RUN,"organization-archive-parallel.yml","queued")
        current["head_sha"]=planner.FAILURE_HEAD
        rows=[job("K8C004"),job("K8C005","in_progress",None)]
        result=planner.make_plan([job("K8C004")],[current],{planner.FAILURE_RUN:rows},
                                 accepted=set(),requested={"K8C004","K8C005"})
        self.assertEqual(result["eligible_packages"],["K8C004"])
        self.assertEqual(result["deferred_live_packages"],["K8C005"])

    def test_requested_scope_limits_retry_to_one_failed_package(self):
        result=planner.make_plan([job("K8C004"),job("K7C015")],[],{},accepted=set(),requested={"K8C004"})
        self.assertEqual(result["eligible_packages"],["K8C004"])

    def test_new_success_without_receipt_blocks_previous_failure(self):
        result=planner.make_plan([job("K8C004"),job("K8C004",conclusion="success")],[],{},accepted=set())
        self.assertEqual(result["eligible_packages"],[])
        self.assertEqual(result["deferred_success_awaiting_receipt"],["K8C004"])

    def test_later_generic_matrix_reserves_k8_pilot_too(self):
        later=run(51571092675,"organization-archive-parallel.yml","queued")
        self.assertIn("K8C010",planner.occupied_packages(later,[]))

    def test_only_exact_original_matrix_excludes_separate_pilot(self):
        original=run(planner.FAILURE_RUN,"organization-archive-parallel.yml","queued")
        original["head_sha"]=planner.FAILURE_HEAD
        self.assertNotIn("K8C010",planner.occupied_packages(original,[]))
        original["head_sha"]="different"
        self.assertIn("K8C010",planner.occupied_packages(original,[]))

    def test_reconciliation_controller_does_not_claim_compilation(self):
        observer=run(123,"organization-archive-queue-reconcile.yml")
        result=planner.make_plan([job("K8C004")],[observer],{123:[]},accepted=set())
        self.assertEqual(result["eligible_packages"],["K8C004"])

    def test_newly_running_owner_withdraws_same_target(self):
        initial=planner.make_plan([job("K8C004")],[],{},accepted=set(),requested={"K8C004"})
        owner=run(99,"verify-archives.yml","pending")
        refreshed=planner.make_plan([job("K8C004")],[owner],{99:[]},accepted=set(),requested={"K8C004"})
        self.assertEqual(initial["eligible_packages"],["K8C004"])
        self.assertEqual(refreshed["eligible_packages"],[])

    def test_successful_no_build_job_does_not_wait_for_nonexistent_receipt(self):
        skipped=job("K8C004",conclusion="success")
        skipped.update(name="Retry original K8C004",steps=[{
            "name":planner.SERIAL_GATE_STEP,"status":"completed","conclusion":"skipped"}])
        result=planner.make_plan([job("K8C004"),skipped],[],{},accepted=set())
        self.assertEqual(result["eligible_packages"],["K8C004"])
        self.assertEqual(result["deferred_success_awaiting_receipt"],[])

    def test_executed_successful_gate_still_waits_for_canonical_receipt(self):
        passed=job("K8C004",conclusion="success")
        passed.update(name="Retry original K8C004",steps=[{
            "name":planner.SERIAL_GATE_STEP,"status":"completed","conclusion":"success"}])
        result=planner.make_plan([job("K8C004"),passed],[],{},accepted=set())
        self.assertEqual(result["eligible_packages"],[])
        self.assertEqual(result["deferred_success_awaiting_receipt"],["K8C004"])

    def test_missing_or_ambiguous_gate_steps_remain_conservative(self):
        for steps in ([],[{"name":planner.SERIAL_GATE_STEP,"status":"completed","conclusion":"skipped"}]*2):
            row=job("K8C004",conclusion="success")
            row.update(name="Retry original K8C004",steps=steps)
            result=planner.make_plan([job("K8C004"),row],[],{},accepted=set())
            self.assertEqual(result["eligible_packages"],[])
            self.assertEqual(result["deferred_success_awaiting_receipt"],["K8C004"])


if __name__ == "__main__":
    unittest.main()
