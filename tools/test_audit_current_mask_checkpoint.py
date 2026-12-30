"""Actual frozen current-mask checkpoint regression tests."""
import json
from pathlib import Path
import unittest
from unittest import mock

import audit_current_mask_checkpoint as audit
from audit_historical_organization import HistoricalOrganizationAudit

ROOT=Path(__file__).resolve().parents[1]


class CurrentMaskTests(unittest.TestCase):
    def run_manifest(self,sub,mutation=None):
        name=audit.PREFIX+sub
        val=json.loads((ROOT/name).read_bytes())
        rows=[]
        history=HistoricalOrganizationAudit(ROOT)
        def check(manifest,target,digest,size,historical=None,role=None):
            self.assertEqual(role,"source" if target.startswith("lean/") else "transported-file")
            path=ROOT/target
            raw=path.read_bytes() if path.is_file() else b""
            if role=="source" and (audit.sha(raw),len(raw))!=(digest,size):
                raw=history.bound_bytes(manifest,historical or target,role,target,digest,size,None)
                self.assertIsNotNone(raw)
            self.assertEqual((audit.sha(raw),len(raw)),(digest,size))
            rows.append({"status":"verified","role":role})
        if mutation is not None:
            mutation(val)
        out=audit.inspect(name,val,rows,check=check,root=ROOT)
        return out,rows

    def test_exact_195_snapshot_rows(self):
        result,rows=self.run_manifest("EVIDENCE_SNAPSHOT_MANIFEST.json")
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),195)
        self.assertEqual(result["historical_unavailable_count"],0)

    def test_exact_accepted_recovery_archive(self):
        result,rows=self.run_manifest("RECOVERY_MANIFEST.json")
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),616)
        self.assertEqual(sum(r["status"]=="verified-historical-archive" for r in rows),597)

    def test_native_recovery_custody_not_new_proof(self):
        result,rows=self.run_manifest("native/RECOVERY_MANIFEST.json")
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),662)
        self.assertEqual(result["historical_unavailable_count"],18)
        self.assertEqual(sum(r["status"]=="verified-historical-archive" for r in rows),644)

    def test_differential_local_gaps_disclosed(self):
        result,rows=self.run_manifest("native/differential_logs/manifest.json")
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),87)
        self.assertEqual(result["historical_unavailable_count"],12)
        self.assertEqual({r["declared_path"] for r in rows if r["status"]=="recorded-historical-unavailable-bytes"},
                         audit.LOCAL_DIFFERENTIAL)

    def test_exact_source_aliases(self):
        result,rows=self.run_manifest("evidence/quotient-instance-evidence/native-source-data-manifest.json")
        self.assertEqual(result["status"],"inspected")
        self.assertEqual(len(rows),10)
        self.assertEqual(result["historical_unavailable_count"],0)

    def test_dependency_cache_not_misrepresented(self):
        for sub,count in (( "evidence/quotient-instance-evidence/dependency-source-object-manifest.json",66),
                          ("evidence/quotient-proof-evidence/dependency-source-object-manifest.json",62),
                          ("proof/dependency-source-object-manifest.json",62)):
            result,rows=self.run_manifest(sub)
            self.assertEqual(result["status"],"inspected")
            self.assertEqual(len(rows),count)
            self.assertEqual(result["historical_unavailable_count"],30)

    def test_tampered_manifest_and_retained_payload_fail(self):
        result,rows=self.run_manifest("EVIDENCE_SNAPSHOT_MANIFEST.json",lambda v:v.clear())
        self.assertEqual(result["status"],"needs-schema-review")
        self.assertEqual(rows,[])
        original=audit.rawfile
        def changed(root,target):
            data=original(root,target)
            if target==audit.PREFIX+"formal/CurrentMaskQuotient.lean.in":
                return data+b" "
            return data
        with mock.patch.object(audit,"rawfile",side_effect=changed):
            result,rows=self.run_manifest("EVIDENCE_SNAPSHOT_MANIFEST.json")
            self.assertEqual(result["status"],"needs-schema-review")
        self.assertIsNone(audit.inspect("unrelated/MANIFEST.json",{},[],check=mock.Mock(),root=ROOT))
