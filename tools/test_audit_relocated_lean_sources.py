import json
import unittest
from pathlib import Path
from unittest.mock import patch

import audit_relocated_lean_sources as h


class RelocatedAuditTests(unittest.TestCase):
    old="lean/P196/Legacy/Basic.lean"
    new="lean/P196/Readable/Basic.lean"
    dep="lean/P196/Legacy/Dep.lean"
    newdep="lean/P196/Readable/Dep.lean"
    manifest="reports/research/fixture/source_manifest.json"
    retained="1"*40
    earlier="2"*40
    original=b"import P196.Legacy.Dep\nnamespace X\ntheorem t : True := True.intro\nend X\n"
    historical=b"import P196.Legacy.Dep\nnamespace X\ntheorem saved : True := True.intro\nend X\n"
    current=b"import P196.Readable.Dep\nnamespace X\ntheorem t : True := True.intro\nend X\n"

    def setUp(self):
        self.root=Path("/not-a-real-audit-checkout")
        self.audit=h.RelocatedLeanAudit(self.root)
        g,s,_=h.identity(self.original)
        ng,ns,_=h.identity(self.current)
        self.ledger={"path_mappings":[
            dict(original_prefix=self.old,current_prefix=self.new,retained_snapshot=self.retained,
                 retained_git_blob=g,retained_sha256=s,current_sha256=ns,reason="Exact reviewed import relocation"),
            dict(original_prefix=self.dep,current_prefix=self.newdep,reason="Exact related module relocation")]}
        self.manifest_raw=b'{"scope":"historical fixture"}\n'
        self.current_files={self.manifest:self.manifest_raw,self.new:self.current,
                            "docs/audit/preservation_changes.json":json.dumps(self.ledger).encode()}
        self.saved={(self.retained,self.manifest):self.manifest_raw,
                    (self.retained,self.old):self.original,(self.earlier,self.old):self.historical}
        self.audit.current_file=lambda name:self.current_files[name]
        self.audit.source=lambda commit,path:self.saved[(commit,path)]
        self.audit.retained_ancestor=lambda snapshot:self.assertEqual(snapshot,self.retained)

    def check(self,raw=None,snapshot=None,**kwargs):
        g,s,n=h.identity(self.original if raw is None else raw)
        return self.audit.inspect(self.manifest,self.old,kwargs.get("expected",s),n,snapshot,
                                  kwargs.get("role","file"),g)

    def test_unversioned_exact_manifest_and_source_bound(self):
        result=self.check()
        self.assertEqual(result["status"],"verified-historical-git")
        self.assertEqual(result["resolved_path"],self.new)
        self.assertEqual(result["manifest_snapshot_commit"],self.retained)
        self.assertEqual(result["snapshot_git_blob_sha1"],h.identity(self.original)[0])
        self.assertNotEqual(result["actual_git_blob_sha1"],result["snapshot_git_blob_sha1"])

    def test_differing_earlier_pin_is_read(self):
        result=self.check(self.historical,self.earlier,role="source")
        self.assertEqual(result["status"],"verified-historical-git")
        self.assertEqual(result["snapshot_commit"],self.earlier)
        self.assertEqual(result["snapshot_sha256"],h.identity(self.historical)[1])

    def test_different_bytes_require_pin(self):
        self.assertEqual(self.check(self.historical)["status"],"missing")

    def test_mutated_manifest_fails(self):
        self.current_files[self.manifest]=b"changed"
        self.assertEqual(self.check()["status"],"missing")

    def test_current_content_edit_fails(self):
        forged=self.current.replace(b"theorem t",b"theorem changed")
        self.current_files[self.new]=forged
        self.ledger["path_mappings"][0]["current_sha256"]=h.identity(forged)[1]
        self.current_files["docs/audit/preservation_changes.json"]=json.dumps(self.ledger).encode()
        result=self.check()
        self.assertEqual(result["status"],"missing")
        self.assertIn("outside exact mapped",result["detail"])

    def test_nonallowed_path_only_and_generated_source_roles_never_rebound(self):
        self.assertIsNone(self.audit.inspect(self.manifest,self.old,None,None,None,"current-dependency-path",None))
        self.assertIsNone(self.audit.inspect(self.manifest,self.old,h.identity(self.original)[1],None,None,"generated-source",None))

    def test_invalid_declared_commit_and_ambiguous_mapping_fail(self):
        self.assertEqual(self.check(snapshot="not-a-ref")["status"],"missing")
        self.audit._ledger=None
        self.ledger["path_mappings"].append(dict(original_prefix=self.old,current_prefix=self.dep))
        self.current_files["docs/audit/preservation_changes.json"]=json.dumps(self.ledger).encode()
        self.assertEqual(self.check()["status"],"missing")


class ExactD64bClosingPinTests(unittest.TestCase):
    def test_content_bound_source_commit(self):
        name="research/checkpoints/example/source_manifest.json"
        target="lean/P196/Old/Basic.lean"
        commit="1"*40
        row={"git_blob":"2"*40,"sha256":"3"*64,"bytes":123}
        raw=json.dumps({"accepted_source_commits":[commit],"files":{target:row}}).encode()
        git,sha,_=h.identity(raw)
        fixture={name:{"manifest_git":git,"manifest_sha256":sha,"pin":commit,
                       "declared_field":"accepted_source_commits",
                       "rows":{target:(row["git_blob"],row["sha256"],row["bytes"])}}}
        with patch.object(h,"D64B_CLOSING_SOURCE_PINS",fixture):
            self.assertEqual(h.d64b_closing_source_pin(name,target,raw),commit)
            self.assertIsNone(h.d64b_closing_source_pin(name,target+"x",raw))
            with self.assertRaises(ValueError):
                h.d64b_closing_source_pin(name,target,raw+b" ")


class ExactPrivateProviderTests(unittest.TestCase):
    def test_exact_provider_and_unchanged_declaration_only(self):
        old="lean/P196/Legacy/Consumer.lean";new="lean/P196/Subject/Consumer.lean"
        dep="lean/P196/Legacy/Provider.lean";newdep="lean/P196/Subject/Provider.lean"
        mapping={"original_prefix":old,"current_prefix":new,"private_module_rebindings":[
            {"consumer_old_path":old,"consumer_new_path":new,"provider_old":"P196.Legacy.Provider",
             "provider_new":"P196.Subject.Provider","unchanged_user_declaration":"X.private_decl"}]}
        ledger={"path_mappings":[mapping,{"original_prefix":dep,"current_prefix":newdep}]}
        source=b"import P196.Legacy.Provider\n  let n := Lean.mkPrivateNameCore `P196.Legacy.Provider\n    `X.private_decl\n"
        wanted=source.replace(b"P196.Legacy.Provider",b"P196.Subject.Provider")
        self.assertEqual(h.rewrite_reviewed_source(source,ledger,mapping),wanted)
        item=mapping["private_module_rebindings"][0]
        item["unchanged_user_declaration"]="X.other"
        with self.assertRaises(ValueError):h.rewrite_reviewed_source(source,ledger,mapping)
        item["unchanged_user_declaration"]="X.private_decl";item["provider_new"]="P196.Wrong.Provider"
        with self.assertRaises(ValueError):h.rewrite_reviewed_source(source,ledger,mapping)
