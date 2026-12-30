"""Actual original Native43 ZIP custody tests (all retained bytes in checkout)."""
from pathlib import Path
import json
import unittest
from unittest import mock
import audit_original_native_manifests as audit
from frozen_test_inputs import fixture_root

ROOT=fixture_root("original-native-manifests")

class Native43OriginalManifestTests(unittest.TestCase):
    def inspect_member(self,member,mutate=None):
        name=audit.ROOT+"originals/"+member
        val=json.loads((ROOT/name).read_bytes())
        if mutate:mutate(val)
        rows=[]
        def check(manifest,target,digest,size,role=None,expected_git_blob=None,**kwargs):
            self.assertEqual(role,"transported-file")
            raw=(ROOT/target).read_bytes()
            self.assertEqual(audit.identity(raw),(expected_git_blob,digest,size))
            rows.append({"status":"verified","role":role})
        return audit.inspect(name,val,rows,check=check,root=ROOT),rows
    def test_all_five_original_members(self):
        total=0
        for member,pin in audit.PINS.items():
            result,rows=self.inspect_member(member)
            self.assertEqual(result["status"],"inspected",str(result))
            self.assertEqual(len(rows),pin[6]+1)
            self.assertEqual(result["provider_payloads_rehashed"],False)
            self.assertEqual(result["proof_promotion"],False)
            total+=len(rows)
        self.assertEqual(total,137)
    def test_tampered_original_and_unrelated_manifest(self):
        result,rows=self.inspect_member("RESTORE_MANIFEST.json",lambda x:x.update(status="PASS"))
        self.assertEqual(result["status"],"needs-schema-review")
        self.assertEqual(rows,[])
        self.assertIsNone(audit.inspect("unrelated/MANIFEST.json",{},[],check=mock.Mock(),root=ROOT))
