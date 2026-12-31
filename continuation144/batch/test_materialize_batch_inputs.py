#!/usr/bin/env python3
"""Owned finite delivery fixtures; no production DATA or program execution."""
from pathlib import Path
import argparse
import copy
import importlib.util
import json
import tempfile
import unittest
from unittest import mock
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("owned_batch_materializer",HERE/"materialize_batch_inputs.py")
P=importlib.util.module_from_spec(spec);spec.loader.exec_module(P)
def encode(value):
    return (json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf-8")
def fixture(root):
    value={"unicode":"\u03bb","integer":9007199254740991,"truth":True,"items":[None,{"x":"\n\t"}]}
    raw=encode(value);script=b'raise AssertionError("packed content must not be executed")\n'
    records=[{"path":"nested/owned.json","identity":P.pin(raw),"encoding":"json-pretty2","body":value},
             {"path":"owned.py","identity":P.pin(script),"encoding":"utf8","body":script.decode()}]
    pack_root=root/"packs";pack_root.mkdir()
    pack=encode({"schema":P.SCHEMA,"index":0,"files":records})
    file=pack_root/"batch-inputs-00.json";file.write_bytes(pack)
    index={"schema":P.SCHEMA+".index","execution_authority":None,"runtime_result":None,
           "limits":{"pack_bytes":P.PACK_CAP,"file_bytes":P.FILE_CAP,"total_original_bytes":P.TOTAL_CAP,
                     "maximum_packs":P.MAX_PACKS,"maximum_files":P.MAX_FILES},
           "files":{r["path"]:{"identity":r["identity"],"pack":0,"encoding":r["encoding"]} for r in records},
           "packs":[{"file":file.name,"identity":P.pin(pack),"index":0,"files":[r["path"] for r in records]}],
           "total_files":len(records),"total_original_bytes":sum(r["identity"]["bytes"] for r in records)}
    return {"root":pack_root,"index":index,"out":root/"restored","records":records,"pack":pack}
def run_fixture(f):
    raw=encode(f["index"]);return P.materialize(f["root"],raw,P.pin(raw),f["out"])
def replace_pack(f,records):
    raw=encode({"schema":P.SCHEMA,"index":0,"files":records})
    (f["root"]/"batch-inputs-00.json").write_bytes(raw)
    f["index"]["packs"][0]["identity"]=P.pin(raw)
class DeliveryTests(unittest.TestCase):
    def test01_complete_json_and_literal_bytes_restore_without_execution(self):
        with tempfile.TemporaryDirectory() as temp:
            f=fixture(Path(temp));r=run_fixture(f)
            self.assertEqual(r["status"],"ALL_ORIGINAL_BYTES_RESTORED");self.assertEqual(r["total_files"],2)
            self.assertFalse(r["contents_executed"]);self.assertIsNone(r["production_DATA"])
            for record in f["records"]:self.assertEqual((f["out"]/record["path"]).read_bytes(),P.original(record))
    def test02_changed_selected_pack_refuses_before_original_file_creation(self):
        with tempfile.TemporaryDirectory() as temp:
            f=fixture(Path(temp));(f["root"]/"batch-inputs-00.json").write_bytes(f["pack"]+b"\n")
            with self.assertRaisesRegex(ValueError,"WHOLE_SELECTED_PACK"):run_fixture(f)
            self.assertEqual(list(f["out"].iterdir()),[])
    def test03_missing_extra_duplicate_rows_and_duplicate_json_keys_refuse(self):
        for mode in ("missing","extra","duplicate"):
            with self.subTest(mode=mode),tempfile.TemporaryDirectory() as temp:
                f=fixture(Path(temp));records=copy.deepcopy(f["records"])
                if mode=="missing":records.pop()
                elif mode=="extra":records.append(dict(records[0],path="unexpected.json"))
                else:records[1]=copy.deepcopy(records[0])
                replace_pack(f,records)
                with self.assertRaisesRegex(ValueError,"WHOLE_PACK_ROW_DOMAIN"):run_fixture(f)
        with self.assertRaisesRegex(ValueError,"DUPLICATE_JSON_KEY"):P.parsed(b'{"x":1,"x":2}')
    def test04_reencoded_original_hash_is_independent_of_pack_hash(self):
        with tempfile.TemporaryDirectory() as temp:
            f=fixture(Path(temp));records=copy.deepcopy(f["records"]);records[0]["body"]["integer"]-=1
            replace_pack(f,records)
            with self.assertRaisesRegex(ValueError,"EXACT_ORIGINAL_WHOLE_BODY"):run_fixture(f)
    def test05_noncanonical_or_unsafe_json_is_not_silently_normalized(self):
        raw=b'{"x":1}\n';record={"path":"owned.json","identity":P.pin(raw),"encoding":"json-pretty2","body":{"x":1}}
        with self.assertRaisesRegex(ValueError,"EXACT_ORIGINAL_WHOLE_BODY"):P.original(record)
        record["encoding"]="utf8";record["body"]=raw.decode();self.assertEqual(P.original(record),raw)
        for value in (1.5,9007199254740992):
            record["encoding"]="json-pretty2";record["body"]={"x":value}
            with self.assertRaises(ValueError):P.original(record)
    def test06_traversal_pack_symlink_and_output_symlink_refuse(self):
        for path in ("../escape","/absolute","x/../escape","x\\y","x//y"):
            with self.subTest(path=path),self.assertRaises(ValueError):P.path(path)
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);f=fixture(root);file=f["root"]/"batch-inputs-00.json"
            target=root/"owned-target";target.write_bytes(f["pack"]);file.unlink();file.symlink_to(target)
            with self.assertRaisesRegex(ValueError,"BOUNDED_REGULAR_INPUT"):run_fixture(f)
        with tempfile.TemporaryDirectory() as temp:
            root=Path(temp);f=fixture(root);f["out"].symlink_to(root/"absent")
            with self.assertRaisesRegex(ValueError,"FRESH_PRIVATE_OUTPUT"):run_fixture(f)
    def test07_exact_file_and_total_boundaries_refuse_excess(self):
        record={"path":"owned.txt","identity":P.pin(b"abc"),"encoding":"utf8","body":"abc"}
        with mock.patch.object(P,"FILE_CAP",3):
            self.assertEqual(P.original(record),b"abc");bigger=dict(record,body="abcd",identity=P.pin(b"abcd"))
            with self.assertRaisesRegex(ValueError,"PIN_BYTES"):P.original(bigger)
        with tempfile.TemporaryDirectory() as temp:
            f=fixture(Path(temp))
            with mock.patch.object(P,"TOTAL_CAP",f["index"]["total_original_bytes"]-1):
                f["index"]["limits"]["total_original_bytes"]=P.TOTAL_CAP
                with self.assertRaisesRegex(ValueError,"ORIGINAL_TOTAL_BOUND"):run_fixture(f)
        with tempfile.TemporaryDirectory() as temp:
            f=fixture(Path(temp))
            with mock.patch.object(P,"MAX_FILES",1):
                with self.assertRaisesRegex(ValueError,"BOUNDED_PACK_DOMAIN"):run_fixture(f)
    def test08_existing_output_and_wrong_index_are_never_overwritten(self):
        with tempfile.TemporaryDirectory() as temp:
            f=fixture(Path(temp));f["out"].mkdir();sentinel=f["out"]/"keep";sentinel.write_bytes(b"original")
            with self.assertRaisesRegex(ValueError,"FRESH_PRIVATE_OUTPUT"):run_fixture(f)
            self.assertEqual(sentinel.read_bytes(),b"original")
        with tempfile.TemporaryDirectory() as temp:
            f=fixture(Path(temp));raw=encode(f["index"]);wrong=dict(P.pin(raw),git_blob="0"*40)
            with self.assertRaisesRegex(ValueError,"EXACT_PACK_INDEX"):P.materialize(f["root"],raw,wrong,f["out"])
            self.assertFalse(f["out"].exists())
def main():
    parser=argparse.ArgumentParser();parser.add_argument("--result",required=True);args=parser.parse_args()
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(DeliveryTests)
    if suite.countTestCases()!=8:raise RuntimeError("EXACT8_DELIVERY_CASES")
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    receipt={"schema":P.SCHEMA+".owned-fixtures","cases":8,"ran":result.testsRun,
             "failures":len(result.failures),"errors":len(result.errors),"skipped":len(result.skipped),
             "successful":result.wasSuccessful(),"fixture_names":unittest.defaultTestLoader.getTestCaseNames(DeliveryTests),
             "production_DATA":None,"network_requests":0,"native_commands":0}
    with Path(args.result).open("xb") as stream:stream.write(encode(receipt))
    return 0 if result.wasSuccessful() and result.testsRun==8 and not result.skipped else 1
if __name__=="__main__":raise SystemExit(main())
