"""Pure regression checks for the fresh E1 local envelope; never starts Lean."""
import copy
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

W=Path(__file__).resolve().parents[1]
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module);return module
A=load("fresh_e1_adapter_tests",W/"controls/local_adapter.py")
H=load("fresh_e1_source_tests",W/"controls/source_successor.py")

class FreshE1Tests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.C=A.read(W/"CONFIG.local.json");cls.T=A.selection("a0")
        cls.old=(W/"historical/v2/inputs/repair/source.lean.txt").read_bytes()
        cls.new=(W/"inputs/repair/source.lean.txt").read_bytes()
        cls.delta=A.read(W/"inputs/repair/delta.json")
        cls.restored=A.read(W/"inputs/restoration/ACTUAL_PROVIDER124_RESTORATION.json")

    def test_exact_integrated_metadata_and_original_contract(self):
        D,P,O,spec,providers,old=A.original(self.C,"a0")
        self.assertEqual(spec["source_git_sha1"],H.SELECTED)
        self.assertEqual(len(providers),124)
        self.assertEqual([len(spec["source_queries"]),0,len(spec["imported_axiom_queries"]),
                          len(spec["audit_queries"])],[3,0,3,3])
        auth=A.authority(self.C,self.T,providers)
        self.assertEqual(auth["local_consumption_union"],759)
        self.assertEqual(auth["provider_overlap"],0)

    def test_missing_reservation_rejected(self):
        with self.assertRaises(A.LocalError):A.reservation(b"",self.T)

    def test_consumed_selected_source_rejected(self):
        with self.assertRaises(A.LocalError):A.unconsumed(self.T,[self.T["source"]],[])

    def test_existing_module_rejected(self):
        with self.assertRaises(A.LocalError):
            A.unconsumed(self.T,[],[{"module":self.T["module"],"source":{"git_blob":"0"*40}}])

    def test_exact_one_block_forward_and_inverse(self):
        H.apply_delta(self.old,self.new,self.delta,A.need,A.pin)

    def test_changed_selected_bytes_rejected(self):
        with self.assertRaises(A.LocalError):
            H.apply_delta(self.old,self.new+b" ",self.delta,A.need,A.pin)

    def test_additional_proof_edit_rejected(self):
        d=copy.deepcopy(self.delta);d["edits"].append(d["edits"][0])
        with self.assertRaises(A.LocalError):H.apply_delta(self.old,self.new,d,A.need,A.pin)

    def test_provider_substitution_rejected(self):
        r=copy.deepcopy(self.restored);r["records"][0]["object"]["actual_pin"]["sha256"]="0"*64
        with self.assertRaises(A.LocalError):H.restoration_view(r,{},A.need)

    def test_missing_provider_pair_rejected(self):
        with tempfile.TemporaryDirectory(prefix="p196-e1-pure-pair-") as td:
            root=Path(td);cache=root/"cache";source=cache/"sources/Test/Fixture.lean"
            source.parent.mkdir(parents=True);source.write_bytes(b"synthetic test source")
            obj=cache/"lib/Test/Fixture.olean"
            sp=A.pin(source.read_bytes());op=A.pin(b"synthetic missing object")
            row={"module":"Test.Fixture","complete":True,"files":{
                "source":{"status":"EXACT_WHOLE_READBACK","pin":sp,"destination":str(source)},
                "object":{"status":"EXACT_WHOLE_READBACK","pin":op,"destination":str(obj)}}}
            receipt={"required":1,"complete":1,"native_actions":0,"provider_builds":0,
                     "provider_replays":0,"destination":str(cache),"rows":[row]}
            p=root/"receipt.json";p.write_bytes(A.encoded(receipt))
            D={"restoration":{"path":str(p),"pin":A.pin(p.read_bytes())},"provider_cache":str(cache)}
            providers={"Test.Fixture":{"module":"Test.Fixture","raw_source":sp,"raw_object":op}}
            with self.assertRaises(FileNotFoundError):A.pairs(D,providers)

    def test_changed_runtime_mode_rejected(self):
        old=A.read(W/"inputs/runtime/ORIGINAL_RUNTIME_READINESS.json")
        new=A.read(W/"inputs/runtime/RUNTIME_READINESS.json")
        new["records"][0]["actual"]["permissions"]^=0o100
        with self.assertRaises(A.LocalError):H.runtime_metadata(old,new,A.need)

    def test_duplicate_synthetic_entry_rejected(self):
        with tempfile.TemporaryDirectory(prefix="p196-e1-pure-entry-") as td:
            target={"source":"f"*40,"module":"SYNTHETIC_NOT_A_NATIVE_ENTRY"}
            A.consume_once(Path(td),target,{"synthetic_test_only":True})
            with self.assertRaises(FileExistsError):
                A.consume_once(Path(td),target,{"synthetic_test_only":True})

if __name__=="__main__":unittest.main(verbosity=2)
