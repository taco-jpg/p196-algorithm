"""Regression tests for exact root-relative manager630 archive custody."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest import mock

import audit_manager630_checkpoint as audit

ROOT=Path(__file__).resolve().parents[1]
if not (ROOT/audit.PATH).is_file():
    ROOT=Path(__file__).resolve().parent/"fixture"


class Manager630CheckpointTests(unittest.TestCase):
    def test_47_paths_resolve_from_root_and_exact_bytes(self):
        value=json.loads((ROOT/audit.PATH).read_bytes());rows=[]
        def check(name,target,sha,size,role,expected_git_blob):
            self.assertEqual(role,"transported-file")
            self.assertEqual(audit.identity((ROOT/target).read_bytes()),(expected_git_blob,sha,size))
            rows.append({"status":"verified","role":role})
        result=audit.inspect(audit.PATH,value,rows,check=check,root=ROOT)
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),47)

    def test_missing_or_changed_manifest_fails_closed(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);p=root/audit.PATH;p.parent.mkdir(parents=True)
            shutil.copyfile(ROOT/audit.PATH,p);p.write_bytes(p.read_bytes()+b" ")
            rows=[];cb=mock.Mock()
            result=audit.inspect(audit.PATH,json.loads(p.read_bytes()),rows,check=cb,root=root)
            self.assertEqual(result["status"],"needs-schema-review")
            cb.assert_not_called()

    def test_unrelated_manifest_not_admitted(self):
        self.assertIsNone(audit.inspect("research/checkpoints/other/MANIFEST.json",{},[],
            check=mock.Mock(),root=ROOT))
