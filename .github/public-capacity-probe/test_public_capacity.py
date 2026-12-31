#!/usr/bin/env python3
"""Owned cases for the finite public path and new-reason capacity proposal."""
import copy
import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import public_manifest_rebind_core as C
import public_manifest_rebind_core_before_capacity as BEFORE
import public_manifest_binding_cli as CLI
import publish_public_outputs as P
import test_public_manifest_rebinding as F

CAP = 120000
BLOB_CAP = 100663296
REASON = "Preserved public addition."
ROW_PIN = {"bytes":3818306,"sha256":"cfe58429a39c11bcb06768b00afb18bf984a7a170b3c96c27df27da1e822d2d9","git_blob":"07a6c61398df7c748ad043f1b1ae82ab55c15735"}

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def listing(count, sizes):
    tail = "       1" if sizes else ""
    return b"".join(("100644 blob "+"a"*40+tail+"\towned-%06d.txt\0"%i).encode()
                    for i in range(count))

def old_run(f):
    with patch.object(F,"C",BEFORE):
        return F.run(f)

def compare_derivations(test,f):
    old=old_run(copy.deepcopy(f))
    new=F.run(copy.deepcopy(f))
    a,b=json.loads(old["map"]),json.loads(new["map"])
    count=f["context"]["original_row_counts"]["new_files"]
    test.assertEqual(a["moves"],b["moves"])
    test.assertEqual(a["edits"],b["edits"])
    test.assertEqual(a["new_files"][:count],b["new_files"][:count])
    test.assertEqual(len(a["new_files"]),len(b["new_files"]))
    for before,after in zip(a["new_files"][count:],b["new_files"][count:]):
        test.assertEqual(before["reason"],"Preserved public subject-tree addition at "
                         +f["context"]["target_commit"]+".")
        test.assertEqual(after["reason"],REASON)
        test.assertEqual({k:v for k,v in before.items() if k!="reason"},
                         {k:v for k,v in after.items() if k!="reason"})
    test.assertEqual(len(old["map"])-len(new["map"]),57*new["new_declarations"])
    test.assertEqual(F.inverse(old["map"],old["map_evidence"]),f["raw"])
    test.assertEqual(F.inverse(new["map"],new["map_evidence"]),f["raw"])
    return old,new

class CapacityCases(unittest.TestCase):
    def test01_only_the_selected_path_capacity_changes(self):
        self.assertEqual(CLI.MAX_PATHS,CAP)
        self.assertEqual(P.MAX_PATHS,CAP)
        self.assertEqual(C.MAX_MANIFEST_BYTES,BLOB_CAP)
        self.assertEqual(CLI.MAX_BLOB,BLOB_CAP)
        self.assertEqual(P.BLOB_CAP,BLOB_CAP)
        self.assertEqual(CLI.MAX_EVIDENCE,2147483648)
        self.assertEqual(P.OUTPUT_TOTAL,2147483648)
        self.assertEqual(P.MAX_DIRECTORIES,200000)
        self.assertEqual(P.MAX_CHANGED_DIRECTORIES,64)
        self.assertEqual(P.WIRE_CAP,150994944)
        self.assertEqual(P.STREAM_CAP,67108864)

    def test02_actual_cli_parser_accepts_exact_boundary_and_refuses_overflow(self):
        selected={"commit":"b"*40,"tree":"c"*40}
        class Evidence:
            def __init__(self):
                self.rows=[]
            def write(self,name,raw):
                self.rows.append((name,pin(raw)))
        with tempfile.TemporaryDirectory() as tmp:
            for count in (CAP,CAP+1):
                with self.subTest(count=count):
                    raw=listing(count,True)
                    evidence=Evidence()
                    with patch.object(CLI,"commit") as commit,patch.object(CLI,"git",return_value=raw) as git:
                        if count==CAP:
                            result=CLI.tree(Path(tmp),selected,evidence,"owned")
                            self.assertEqual(len(result),CAP)
                            self.assertEqual(result["owned-119999.txt"],
                                {"mode":"100644","type":"blob","git_blob":"a"*40,"bytes":1})
                        else:
                            with self.assertRaisesRegex(ValueError,"Selected finite public tracked-path limit"):
                                CLI.tree(Path(tmp),selected,evidence,"owned")
                        commit.assert_called_once_with(Path(tmp),selected)
                        git.assert_called_once_with(Path(tmp),["ls-tree","-r","-z","-l","--full-tree","b"*40])
                    self.assertEqual(evidence.rows,[("trees/owned.ls-tree",pin(raw))])

    def test03_actual_publisher_inventory_keeps_the_exact_boundary(self):
        raw=listing(CAP,False)
        result=P.inventory(raw)
        self.assertEqual(len(result),CAP)
        self.assertEqual(result["owned-119999.txt"],{"mode":"100644","type":"blob","sha":"a"*40})
        with self.assertRaisesRegex(P.C.Refuse,"NUL_TERMINATED_INVENTORY"):
            P.inventory(listing(CAP+1,False))
        with self.assertRaisesRegex(P.C.Refuse,"NUL_TERMINATED_INVENTORY"):
            P.inventory(raw[:-1])

    def test04_larger_domain_keeps_all_tuple_and_path_refusals(self):
        for expected,raw in (
            (P.C.Refuse,listing(1,False)+listing(1,False)),
            (P.R.Refusal,("100644 blob "+"a"*40+"\t../outside\0").encode()),
            (P.C.Refuse,("100644 commit "+"a"*40+"\towned.txt\0").encode()),
            (P.C.Refuse,("100644 blob "+"z"*40+"\towned.txt\0").encode()),
        ):
            with self.subTest(raw=raw):
                with self.assertRaises(expected):
                    P.inventory(raw)
        selected={"commit":"b"*40,"tree":"c"*40}
        class Evidence:
            def write(self,*args):
                pass
        with tempfile.TemporaryDirectory() as tmp:
            for raw in (
                listing(1,True)+listing(1,True),
                ("100644 blob "+"a"*40+" 1\t../outside\0").encode(),
                ("100644 blob "+"a"*40+" x\towned.txt\0").encode(),
            ):
                with self.subTest(raw=raw),patch.object(CLI,"commit"),patch.object(CLI,"git",return_value=raw):
                    with self.assertRaises(ValueError):
                        CLI.tree(Path(tmp),selected,Evidence(),"owned")

    def test05_new_reason_preserves_existing_rows_and_the_complete_inverse(self):
        f=F.fixture()
        compare_derivations(self,f)
        f=F.fixture()
        f["bodies"]["research/unicode-\u03bb.json"]=b"owned Unicode path\n"
        F.refresh(f)
        compare_derivations(self,f)

    def test06_explicit_target_chain_and_relocation_history_remain_exact(self):
        f=F.fixture()
        operation=F.LiteralRelocationTests.select(f)
        old,new=compare_derivations(self,f)
        row=next(r for r in json.loads(new["map"])["new_files"] if r["path"]==operation["destination"])
        self.assertEqual(row["path_relocations"][0]["source_commit"],F.INSPECTED)
        self.assertEqual(row["path_relocations"][0]["target_commit"],F.NEXT)
        self.assertEqual(row["path_relocations"][0]["old_path"],operation["path"])
        self.assertEqual(old["extension_relocations"],new["extension_relocations"])
        f["context"]["target_commit"]="d"*40
        with self.assertRaises(ValueError):
            F.run(f)

    def test07_unrelated_splice_and_evidence_cardinality_are_not_expanded(self):
        P.verify_splices(b"",b"",[])
        with self.assertRaisesRegex(P.C.Refuse,"FINITE_COMPLETE_SPLICE_DOMAIN"):
            P.verify_splices(b"",b"",[None]*200001)
        import ast
        source=Path(P.__file__).read_text("utf-8")
        tree=ast.parse(source)
        definitions={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
        def bounded_guard(name,label):
            for n in ast.walk(definitions[name]):
                if isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=="need":
                    if len(n.args)>1 and isinstance(n.args[1],ast.Constant) and n.args[1].value==label:
                        return n.args[0]
            self.fail("Missing exact guard "+label)
        for name,label,maximum in (
            ("verify_splices","FINITE_COMPLETE_SPLICE_DOMAIN",200000),
            ("proof_chain","COMPLETE_PHASE_EVIDENCE_DOMAIN",100000),
        ):
            guard=bounded_guard(name,label)
            bounds=[n.comparators[0].value for n in ast.walk(guard)
                    if isinstance(n,ast.Compare) and len(n.ops)==1 and isinstance(n.ops[0],ast.LtE)
                    and isinstance(n.comparators[0],ast.Constant)]
            self.assertEqual(bounds,[maximum])

    def test08_complete_fixed_addition_rows_keep_canonical_framing(self):
        raw=Path(__file__).with_name("current_additions.compact.json").read_bytes()
        self.assertEqual(pin(raw),ROW_PIN)
        rows=json.loads(raw)
        self.assertEqual(len(rows),12061)
        self.assertEqual(len({r["path"] for r in rows}),12061)
        before=after=0
        for r in rows:
            original={"path":r["path"],"blob":r["blob"],"mode":r["mode"],
                      "reason":"Preserved public subject-tree addition at "+"0"*40+"."}
            current=copy.deepcopy(original)
            current["reason"]=REASON
            a,b=F.L.render_row(original),F.L.render_row(current)
            self.assertEqual(json.loads(a),original)
            self.assertEqual(json.loads(b),current)
            self.assertEqual(len(a)-len(b),57)
            before+=len(a)+2
            after+=len(b)+2
        self.assertEqual(before,4045740)
        self.assertEqual(after,3358263)
        self.assertEqual(before-after,687477)

    def test09_all_three_sweeps_use_catalog_references_checkpoints(self):
        import test_public_outputs as PT
        expected=["owned-manifest-binding-cases","derive-complete-public-preservation-map",
                  "check-initial-physical-preservation","check-initial-baseline-accounting"]
        for sweep in range(1,4):
            for family in ("catalog","references","checkpoints"):
                for operation in ("capture","generate","bind"):
                    expected.append("%s-sweep-%d-%s"%(operation,sweep,family))
        expected.extend(["require-stable-complete-generated-sweep",
            "final-check-physical-preservation","final-check-baseline-accounting",
            "final-check-references","final-check-checkpoints","final-check-catalog",
            "final-check-physical-layout","final-check-documentation-language"])
        self.assertEqual(P.STAGES,expected)
        with tempfile.TemporaryDirectory() as tmp:
            f=PT.model(Path(tmp))
            phases=P.phase_domain(f["maintenance"],f["repo"],f["controls"],f["evidence"],f["python"],f["git"])
            self.assertEqual(len(phases),48)
            self.assertEqual(len(f["maintenance"]["commands"]),39)
            bad=copy.deepcopy(f["maintenance"])
            bad["commands"][4:13]=bad["commands"][7:13]+bad["commands"][4:7]
            with self.assertRaisesRegex(P.C.Refuse,"EXACT_THIRTY_NINE_SELECTED_STAGES"):
                P.phase_domain(bad,f["repo"],f["controls"],f["evidence"],f["python"],f["git"])

if __name__=="__main__":
    unittest.main(verbosity=2)
