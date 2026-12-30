"""Actual frozen provider transport fixtures and failure-closed pin checks."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest
import audit_earlier100_provider_custody as audit

ROOT=Path(__file__).resolve().parents[1]
if not (ROOT/audit.COMMON).is_file():
    ROOT=ROOT/"p196-canonical-repair-worktree"
PRE_ROOT=ROOT if (ROOT/audit.PRE_RECEIPT).is_file() else Path(__file__).resolve().parent/"pre-fixture"


class ProviderCustodyTests(unittest.TestCase):
    def scope(self,name,root=ROOT):
        rows=[];value=json.loads((root/name).read_bytes())
        result=audit.inspect(name,value,rows,root=root)
        self.assertEqual(result["status"],"inspected",result)
        return rows

    def test_prebuilt_exact_and_external_identities(self):
        rows=self.scope(audit.PRE,PRE_ROOT)
        self.assertEqual(len(rows),10)
        self.assertEqual(sum(r["status"]=="recorded-independent-external-readback" for r in rows),3)

    def test_common_actual_local_carrier_archive(self):
        self.assertEqual(len(self.scope(audit.COMMON)),29)

    def test_original_zip_exact_chunks(self):
        self.assertEqual(len(self.scope(audit.ZIP)),44)

    def test_five_exact_original_objects(self):
        self.assertEqual(len(self.scope(audit.FIVE)),17)

    def test_altered_manifest_fails_closed(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);p=root/audit.COMMON;p.parent.mkdir(parents=True)
            p.write_bytes((ROOT/audit.COMMON).read_bytes()+b" ")
            rows=[];result=audit.inspect(audit.COMMON,json.loads(p.read_bytes()),rows,root=root)
            self.assertEqual(result["status"],"needs-schema-review")
            self.assertEqual(rows,[])

if __name__=="__main__":unittest.main()
