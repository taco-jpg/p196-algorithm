"""Regression tests for the exact retained zero-orbit historical receipt."""
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest import mock

import audit_manager529_zero_orbit as audit
from audit_historical_organization import HistoricalOrganizationAudit

ROOT=Path(__file__).resolve().parents[1]
if not (ROOT / audit.PREFIX).is_dir():
    ROOT=ROOT/"p196-subject-composition/worktree"


class Manager529ZeroOrbitTests(unittest.TestCase):
    def inspect(self, basename, root=ROOT, altered=None):
        name=audit.PREFIX+"/"+basename
        value=json.loads((root/name).read_bytes()) if altered is None else altered
        rows=[]
        history=HistoricalOrganizationAudit(root)
        def check(name,target,digest,size,historical=None,role="file",expected_git_blob=None):
            p=root/target if role in {"transported-file","source"} else (root/name).parent/target
            b=p.read_bytes() if p.is_file() else b""
            if role=="source" and (len(b)!=size or hashlib.sha256(b).hexdigest()!=digest):
                b=history.bound_bytes(name,historical or target,role,target,digest,size,expected_git_blob)
                self.assertIsNotNone(b)
            same=len(b)==size and hashlib.sha256(b).hexdigest()==digest
            if expected_git_blob:
                same &= hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==expected_git_blob
            rows.append(dict(status="verified" if same else "digest-mismatch",role=role))
        result=audit.inspect(name,value,rows,check=check,root=root)
        return result,rows

    def test_original_and_publication_rows_all_exact(self):
        result,rows=self.inspect("MANIFEST.json")
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),79)
        self.assertTrue(all(row["status"]=="verified" for row in rows))

    def test_reuse_scope_distinguishes_retained_files_and_unreplayed_pins(self):
        result,rows=self.inspect("REUSE_MANIFEST.json")
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),64)
        self.assertEqual(sum(r["status"]=="verified" for r in rows),36)
        self.assertEqual(sum(r["status"]=="recorded-historical-local-pin" for r in rows),28)
        self.assertEqual(result["dependency_object_pins"],26)
        self.assertEqual(result["local_only_pins"],2)

    def test_altered_manifest_or_receipt_fails_closed(self):
        with tempfile.TemporaryDirectory() as d:
            root=Path(d);folder=root/audit.PREFIX;folder.mkdir(parents=True)
            for n in audit.PINS:
                shutil.copyfile(ROOT/audit.PREFIX/n,folder/n)
            p=folder/"DEPENDENCIES.json";p.write_bytes(p.read_bytes()+b" ")
            result,rows=self.inspect("REUSE_MANIFEST.json",root)
            self.assertEqual(result["status"],"needs-schema-review")
            self.assertEqual(rows,[])

    def test_unrelated_manifest_not_whitelisted(self):
        rows=[]
        self.assertIsNone(audit.inspect("research/checkpoints/other/REUSE_MANIFEST.json",{},rows,
            check=mock.Mock(),root=ROOT))
        self.assertEqual(rows,[])

if __name__ == "__main__":
    unittest.main()
