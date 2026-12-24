"""Source/run/artifact binding fixtures; no network, proof or catalog calls."""
import copy
import importlib.util
from pathlib import Path
import unittest

path = Path(__file__).with_name("preserve_publication_archives.py")
spec = importlib.util.spec_from_file_location("archive_export", path)
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)


class OriginTests(unittest.TestCase):
    def rows(self):
        s = {"source_commit": "a" * 40, "run_id": 3, "run_attempt": 2,
             "conclusion": "success", "artifact_id": 4, "artifact_name": "original",
             "artifact_bytes": 123, "artifact_sha256": "b" * 64}
        r = {"id": 3, "run_attempt": 2, "head_sha": "a" * 40,
             "status": "completed", "conclusion": "success"}
        a = {"id": 4, "name": "original", "size_in_bytes": 123,
             "digest": "sha256:" + "b" * 64, "expired": False,
             "workflow_run": {"id": 3, "head_sha": "a" * 40}}
        return s, r, a

    def test_exact_original_and_failure(self):
        s, r, a = self.rows()
        M.validate_origin(s, r, a)
        s["conclusion"] = r["conclusion"] = "failure"
        M.validate_origin(s, r, a)

    def test_source_run_attempt_and_completion(self):
        s, r, a = self.rows()
        for key, value in (("id", 9), ("run_attempt", 1), ("head_sha", "c" * 40),
                           ("status", "in_progress"), ("conclusion", "failure")):
            bad = dict(r, **{key: value})
            with self.subTest(key=key), self.assertRaises(ValueError):
                M.validate_origin(s, bad, a)

    def test_artifact_identity(self):
        s, r, a = self.rows()
        for key, value in (("id", 9), ("name", "other"), ("size_in_bytes", 124),
                           ("digest", "sha256:" + "c" * 64), ("expired", True)):
            bad = dict(a, **{key: value})
            with self.subTest(key=key), self.assertRaises(ValueError):
                M.validate_origin(s, r, bad)

    def test_artifact_origin(self):
        s, r, a = self.rows()
        for key, value in (("id", 7), ("head_sha", "c" * 40)):
            bad = copy.deepcopy(a)
            bad["workflow_run"][key] = value
            with self.subTest(key=key), self.assertRaises(ValueError):
                M.validate_origin(s, r, bad)

    def test_invalid_declared_identity_or_outcome(self):
        s, r, a = self.rows()
        for key, value in (("source_commit", "branch"), ("conclusion", "cancelled")):
            bad = dict(s, **{key: value})
            changed = dict(r, conclusion=value) if key == "conclusion" else r
            with self.subTest(key=key), self.assertRaises(ValueError):
                M.validate_origin(bad, changed, a)


if __name__ == "__main__":
    unittest.main()
