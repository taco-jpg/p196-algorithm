"""Unselected real-Git fixtures for the exact proposed 146904-path boundary.

Run only with separately reviewed CLI/publisher afterimages. This file changes
no production limit. No network, publication, native compiler, original source
repository or ref update is used. All Git objects below are synthetic data.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import public_manifest_binding_cli as CLI
import publish_public_outputs as P

LEGACY_COUNT = 120000
SELECTED_COUNT = 146904
EXCESS_COUNT = SELECTED_COUNT + 1
EMPTY_BLOB = "e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"


def clean_environment():
    return {
        "PATH": os.defpath, "LANG": "C", "LC_ALL": "C",
        "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_SYSTEM": os.devnull,
        "GIT_CONFIG_GLOBAL": os.devnull, "GIT_TERMINAL_PROMPT": "0",
        "GIT_NO_REPLACE_OBJECTS": "1", "GIT_OPTIONAL_LOCKS": "0",
        "GIT_NO_LAZY_FETCH": "1",
        "GIT_AUTHOR_NAME": "Synthetic capacity fixture",
        "GIT_AUTHOR_EMAIL": "capacity@example.invalid",
        "GIT_COMMITTER_NAME": "Synthetic capacity fixture",
        "GIT_COMMITTER_EMAIL": "capacity@example.invalid",
        "GIT_AUTHOR_DATE": "2000-01-01T00:00:00Z",
        "GIT_COMMITTER_DATE": "2000-01-01T00:00:00Z",
    }


class RealFixed230CapacityTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temporary = tempfile.TemporaryDirectory(prefix="p196-capacity-fixture-")
        cls.addClassCleanup(cls.temporary.cleanup)
        cls.root = Path(cls.temporary.name).resolve()
        cls.repo = cls.root / "repo"
        cls.repo.mkdir()
        cls.serial = 0
        original_environment = dict(os.environ)
        def restore_environment():
            os.environ.clear()
            os.environ.update(original_environment)
        cls.addClassCleanup(restore_environment)
        os.environ.clear()
        os.environ.update(clean_environment())
        cls.git("init", "--quiet")
        if cls.git("hash-object", "-w", "--stdin", data=b"").decode().strip() != EMPTY_BLOB:
            raise ValueError("Exact synthetic empty object required")
        cls.snapshots = {}
        cls.names = [
            "capacity-fixture/bucket-%03d/record-%06d.json" % (i % 256, i)
            for i in range(EXCESS_COUNT)
        ]
        cls.git("read-tree", "--empty")
        previous = 0
        for count in (LEGACY_COUNT, SELECTED_COUNT, EXCESS_COUNT):
            rows = b"".join(
                ("100644 blob " + EMPTY_BLOB + "\t" + cls.names[i]).encode("ascii") + b"\0"
                for i in range(previous, count)
            )
            cls.git("update-index", "-z", "--index-info", data=rows)
            tree = cls.git("write-tree").decode().strip()
            commit = cls.git("commit-tree", tree, data=b"Synthetic capacity boundary\n").decode().strip()
            raw = cls.git("ls-tree", "-r", "-z", "--full-tree", commit)
            if len(raw.split(b"\0")) != count + 1 or not raw.endswith(b"\0"):
                raise ValueError("Actual complete synthetic Git inventory differs")
            cls.snapshots[count] = {"selected": {"commit": commit, "tree": tree}, "raw": raw}
            previous = count
        if cls.git("for-each-ref").strip():
            raise ValueError("Synthetic preparation must not create any ref")

    @classmethod
    def git(cls, *arguments, data=None):
        result = subprocess.run(
            [shutil.which("git") or "git", *arguments],
            cwd=cls.repo, input=data, capture_output=True, check=False,
            timeout=120, env=clean_environment(),
        )
        if result.returncode != 0 or len(result.stdout) > 67108864 or len(result.stderr) > 1048576:
            raise ValueError("Bounded actual synthetic Git child failed: " + repr(arguments)
                             + "; " + result.stderr[:2048].decode("utf-8", errors="replace"))
        return result.stdout

    def evidence(self):
        type(self).serial += 1
        return CLI.Evidence(self.root / ("evidence-%02d" % self.serial), self.repo)

    def actual_cli(self, count):
        return CLI.tree(self.repo, self.snapshots[count]["selected"], self.evidence(),
                        "actual-%d" % count)

    def assert_complete(self, count):
        inventory = self.actual_cli(count)
        parsed = P.inventory(self.snapshots[count]["raw"])
        expected_names = set(self.names[:count])
        self.assertEqual(set(inventory), expected_names)
        self.assertEqual(set(parsed), expected_names)
        expected_cli = {"mode": "100644", "type": "blob", "git_blob": EMPTY_BLOB, "bytes": 0}
        expected_publisher = {"mode": "100644", "type": "blob", "sha": EMPTY_BLOB}
        for name in self.names[:count]:
            self.assertEqual(inventory[name], expected_cli)
            self.assertEqual(parsed[name], expected_publisher)
        hierarchy = P.hierarchy(parsed)
        self.assertEqual(hierarchy["root"], self.snapshots[count]["selected"]["tree"])
        self.assertEqual(len(hierarchy["directories"]), 258)
        self.assertEqual(self.git("for-each-ref"), b"")

    def test01_selected_capacity_and_other_limits(self):
        self.assertEqual(CLI.MAX_PATHS, SELECTED_COUNT)
        self.assertEqual(P.MAX_PATHS, SELECTED_COUNT)
        self.assertEqual(CLI.MAX_BLOB, 100663296)
        self.assertEqual(CLI.MAX_EVIDENCE, 2147483648)
        self.assertEqual(P.BLOB_CAP, 100663296)
        self.assertEqual(P.OUTPUT_TOTAL, 2147483648)
        self.assertEqual(P.STREAM_CAP, 67108864)
        self.assertEqual(P.MAX_DIRECTORIES, 200000)
        self.assertEqual(P.MAX_CHANGED_DIRECTORIES, 64)
        self.assertEqual(P.MAINTENANCE_LIMITS, {
            "cpu_seconds": 1200, "wall_seconds": 1800,
            "address_space_bytes": 8589934592, "stack_bytes": 67108864,
            "affinity_count": 1, "stream_bytes_combined": 67108864,
        })

    def test02_real_legacy_boundary_remains_readable(self):
        self.assert_complete(LEGACY_COUNT)

    def test03_real_selected_boundary_every_tuple_and_tree(self):
        self.assert_complete(SELECTED_COUNT)

    def test04_real_one_excess_cli_refuses(self):
        with self.assertRaisesRegex(ValueError, "Selected finite public tracked-path limit"):
            self.actual_cli(EXCESS_COUNT)

    def test05_real_one_excess_publisher_refuses(self):
        with self.assertRaisesRegex(P.C.Refuse, "NUL_TERMINATED_INVENTORY"):
            P.inventory(self.snapshots[EXCESS_COUNT]["raw"])

    def test06_duplicate_at_same_count_refuses(self):
        rows = self.snapshots[SELECTED_COUNT]["raw"].split(b"\0")
        rows[-2] = rows[0]
        self.assertEqual(len(rows) - 1, SELECTED_COUNT)
        with self.assertRaisesRegex(P.C.Refuse, "UNIQUE_TRACKED_PATH"):
            P.inventory(b"\0".join(rows))

    def test07_missing_nul_and_invalid_mode_refuse(self):
        raw = self.snapshots[SELECTED_COUNT]["raw"]
        with self.assertRaisesRegex(P.C.Refuse, "NUL_TERMINATED_INVENTORY"):
            P.inventory(raw[:-1])
        invalid = b"100600" + raw[6:]
        self.assertEqual(len(invalid), len(raw))
        with self.assertRaisesRegex(P.C.Refuse, "EXACT_TYPED_INVENTORY_ROW"):
            P.inventory(invalid)

    def test08_wrong_selected_tree_refuses(self):
        selected = dict(self.snapshots[SELECTED_COUNT]["selected"])
        selected["tree"] = self.snapshots[LEGACY_COUNT]["selected"]["tree"]
        with self.assertRaisesRegex(ValueError, "Exact tree exists"):
            CLI.tree(self.repo, selected, self.evidence(), "wrong-tree")


if __name__ == "__main__":
    unittest.main(verbosity=2)
