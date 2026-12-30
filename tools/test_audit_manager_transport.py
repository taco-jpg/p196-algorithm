"""Content-bound manager transport regression tests."""
from pathlib import Path
import json
import tempfile
import unittest
from unittest import mock
import audit_manager_transport as audit

ROOT=Path(__file__).resolve().parents[1]
if not (ROOT/audit.CENSUS).is_file():
    ROOT=Path(__file__).resolve().parent/"fixture"


class ManagerTransportTests(unittest.TestCase):
    def inspect(self,name,root=ROOT):
        rows=[]
        value=json.loads((root/name).read_bytes())
        def check(manifest,target,digest,size,historical=None,role=None,expected_git_blob=None):
            self.assertEqual(role,"transported-file")
            raw=(root/target).read_bytes()
            g,h,n=audit.ident(raw)
            self.assertEqual(digest,h)
            if size is not None:self.assertEqual(size,n)
            if expected_git_blob:self.assertEqual(expected_git_blob,g)
            rows.append({"status":"verified","role":role})
        result=audit.inspect(name,value,rows,check=check,root=root)
        return result,rows

    def test_exact_gzip_and_original_file_transport(self):
        name="research/checkpoints/manager529-earlier-history-age/MANIFEST.json"
        result,rows=self.inspect(name)
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(result["payload_records"],16)
        self.assertEqual(len(rows),16)

    def test_author_manifest_frozen_lean_aliases(self):
        name="research/checkpoints/manager529-mandatory-joined-profiles/AUTHOR_MANIFEST.json"
        result,rows=self.inspect(name)
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(result["historical_aliases"],3)
        self.assertEqual(len(rows),36)

    def test_root_relative_checkpoint_records(self):
        name="research/checkpoints/manager599-cn-language-recovered/MANIFEST.json"
        result,rows=self.inspect(name)
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),37)

    def test_exact_census_archive_and_source_only_scope(self):
        result,rows=self.inspect(audit.CENSUS)
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),8)
        self.assertEqual(sum(r["status"]=="verified-historical-archive-member" for r in rows),7)

    def test_tampered_or_unrelated_manifest_is_not_accepted(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);p=root/audit.CENSUS;p.parent.mkdir(parents=True)
            p.write_bytes((ROOT/audit.CENSUS).read_bytes()+b" ")
            cb=mock.Mock()
            result=audit.inspect(audit.CENSUS,json.loads(p.read_bytes()),[],check=cb,root=root)
            self.assertEqual(result["status"],"needs-schema-review")
            cb.assert_not_called()
        self.assertIsNone(audit.inspect("research/checkpoints/other/MANIFEST.json",{},[],check=mock.Mock(),root=ROOT))

if __name__=="__main__":
    unittest.main()
