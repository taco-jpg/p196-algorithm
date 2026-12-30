"""Regression coverage for exact external transport prior readback."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest import mock
import audit_manager_common_provider as audit

ROOT=Path(__file__).resolve().parents[1]
if not (ROOT/audit.PATH).is_file():
    ROOT=Path(__file__).resolve().parent/"fixture"


class ManagerCommonProviderTests(unittest.TestCase):
    def test_external_records_distinct_from_current_replay(self):
        rows=[]
        def check(name,target,digest,size,role,expected_git_blob):
            self.assertEqual(audit.identity((ROOT/target).read_bytes()),(expected_git_blob,digest,size))
            rows.append({"status":"verified","role":role})
        result=audit.inspect(audit.PATH,json.loads((ROOT/audit.PATH).read_bytes()),rows,check=check,root=ROOT)
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),76)
        self.assertEqual(sum(r["status"]=="recorded-independent-external-readback" for r in rows),75)

    def test_tampered_readback_fails_closed(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d)
            for p in (audit.PATH,audit.RECEIPT):
                q=root/p;q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/p,q)
            q=root/audit.RECEIPT;q.write_bytes(q.read_bytes()+b" ")
            rows=[];cb=mock.Mock()
            result=audit.inspect(audit.PATH,json.loads((root/audit.PATH).read_bytes()),rows,check=cb,root=root)
            self.assertEqual(result["status"],"needs-schema-review");cb.assert_not_called()

if __name__=="__main__":unittest.main()
