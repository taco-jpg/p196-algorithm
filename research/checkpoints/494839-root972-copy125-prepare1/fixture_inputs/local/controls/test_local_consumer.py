#!/usr/bin/env python3
"""Meaningful local-entry and provider-context regressions; no native subprocess."""
import contextlib,copy,importlib.util,json,tempfile,types,unittest
from pathlib import Path
from unittest import mock
W=Path(__file__).resolve().parents[1]
S=importlib.util.spec_from_file_location("selected_local_adapter",W/"controls/local_adapter.py")
A=importlib.util.module_from_spec(S);S.loader.exec_module(A)
CONFIG_SHA="df46e4bfc17d66530639dc7c8c1e1ba57f878db5d04a948285b95c3ccbd55108"
class LocalConsumerGates(unittest.TestCase):
 @classmethod
 def setUpClass(cls):
  cls.C,cls.cp=A.configuration(CONFIG_SHA)
  cls.D,cls.P,cls.O,cls.spec,cls.providers,cls.old=A.original(cls.C,"646137")
  cls.target=A.selection("646137")
 def test_exact_reserved_singleton(self):
  result=A.authority(self.C,self.target,self.providers)
  self.assertEqual(result["local_consumption_union"],764)
  self.assertEqual(len(self.providers),125)
  self.assertFalse(result["canonical_registry_adoption_by_this_run"])
  self.assertFalse((A.CONSUMPTION/(self.target["source"]+".json")).exists())
 def test_no_reservation_rejected(self):
  with self.assertRaises(A.LocalError):A.reservation(b"",self.target)
 def test_consumed_source_rejected(self):
  with self.assertRaises(A.LocalError):A.unconsumed(self.target,[self.target["source"]],[])
 def test_already_registered_target_rejected(self):
  with self.assertRaises(A.LocalError):A.unconsumed(self.target,[],[{"module":self.target["module"],"source":{}}])
 def test_missing_exact_local_pair_rejected(self):
  old={m:r for m,r in self.providers.items() if m!=A.LOCAL_PROVIDER_MODULE}
  added,rows=A.local_provider_join(self.D,old)
  changed=copy.deepcopy(rows)
  with tempfile.TemporaryDirectory(prefix="missing-pair-",dir=W) as tmp:
   changed[1]["path"]=str(Path(tmp)/"absent.olean")
   with mock.patch.object(A,"local_provider_join",return_value=(added,changed)),mock.patch.object(A,"historical_pairs",return_value=[]):
    with self.assertRaises(FileNotFoundError):A.pairs(self.D,self.providers)
 def test_changed_historical124_row_rejected(self):
  old=copy.deepcopy({m:r for m,r in self.providers.items() if m!=A.LOCAL_PROVIDER_MODULE})
  m=next(iter(old));old[m]["selected_record"]["source"]["sha256"]="0"*64
  with self.assertRaises(A.LocalError):A.local_provider_join(self.D,old)

 def ready_count_probe(self,declared,records):
  class ReachedPairs(RuntimeError):pass
  with tempfile.TemporaryDirectory(prefix="ready-count-",dir=W) as tmp:
   root=Path(tmp);context=root/"contexts"/"646137";context.mkdir(parents=True)
   identity=root/"runtime-fixture";identity.write_bytes(b"count-only-fixture")
   runtime={"path":str(identity),**A.exact(identity)}
   ready={"status":"PASS_PURE_PREPARATION_UNENTERED","config":self.cp,
          "adapter":self.C["adapter_pin"],"target":"646137","context":str(context),
          "selected_target":self.spec,"provider_count":declared,"context_files":[],
          "runtime_records":[runtime]*1497,"restored_accepted_objects":[{}]*records}
   raw=A.encoded(ready);(context/"READY.json").write_bytes(raw)
   with mock.patch.object(A,"ROOT",root),mock.patch.object(A,"original",return_value=(
       self.D,self.P,self.O,self.spec,self.providers,self.old)),mock.patch.object(
       A,"authority",return_value={"test":"already checked separately"}),mock.patch.object(
       A,"pairs",side_effect=ReachedPairs):
    try:A.run(self.C,self.cp,"646137",A.pin(raw)["sha256"],0)
    except ReachedPairs:return "reached_exact_pair_gate_before_entry"
   self.fail("Count probe unexpectedly passed the stop before entry")
 def test_ready125_reaches_exact_pair_gate(self):
  self.assertEqual(self.ready_count_probe(125,125),"reached_exact_pair_gate_before_entry")
 def test_ready_historical_count_rejected(self):
  with self.assertRaisesRegex(A.LocalError,"Prepared singleton differs"):
   self.ready_count_probe(124,125)
 def test_ready_missing_local_record_rejected(self):
  with self.assertRaisesRegex(A.LocalError,"Incomplete ready inventory"):
   self.ready_count_probe(125,124)

 @contextlib.contextmanager
 def finalizer_fixture(self,count=125):
  # Synthetic bytes exercise finalization only. They are never passed to Lean.
  with tempfile.TemporaryDirectory(prefix="finalizer125-",dir=W) as tmp:
   root=Path(tmp);work=root/"work";evidence=root/"evidence";evidence.mkdir()
   def put(path,raw,mode=0o444):
    path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw);path.chmod(mode);return path
   spec=copy.deepcopy(self.spec)
   for kind in ("source","imported_axiom","audit"):
    source=W/self.C["source_repair"]["files"][kind]["path"]
    put(work/"source"/spec[kind+"_path"],source.read_bytes())
   records=[];source_paths=[];object_paths=[]
   for i in range(count):
    module="Synthetic.Provider"+str(i)
    source=put(root/"providers"/(str(i)+".lean.txt"),("source "+str(i)).encode())
    obj=put(root/"providers"/(str(i)+".olean"),("object "+str(i)).encode())
    source_paths.append(source);object_paths.append(obj)
    records.append({"module":module,"object_path":str(obj),"source_path":str(source),
                    **self.O.fingerprint(obj),"source_identity":self.O.fingerprint(source)})
   runtime=put(root/"runtime.bin",b"synthetic-runtime-no-execution")
   generated=put(work/"objects"/self.O.module_path(spec["module"],".olean"),
                 b"synthetic-new-object-no-execution",0o644)
   report={"restored_accepted_objects":records,"component_verified_prefix":[spec["module"]],
           "modules":[{"module":spec["module"],"status":"SYNTHETIC_PREFIX_ONLY","accepted":False}]}
   saved=[]
   obj=types.SimpleNamespace(work=work,evidence=evidence,report=report,
        runtime_records=[{"path":str(runtime),**self.O.fingerprint(runtime)}],save=lambda:saved.append(True))
   with mock.patch.object(self.O,"TARGETS",[spec]):
    yield obj,source_paths,object_paths,runtime,generated,saved
 def finalize_fixture(self,obj):
  self.assertIs(self.O.LOCAL_FINALIZE_125.__globals__,self.O.__dict__)
  self.assertEqual(self.O.LOCAL_FINALIZE_125.__code__.co_freevars,())
  return self.O.LOCAL_FINALIZE_125(obj)
 @staticmethod
 def change_exact_file(path):
  mode=path.stat().st_mode&0o777;path.chmod(0o644)
  path.write_bytes(path.read_bytes()+b"!");path.chmod(mode)

 def test_finalizer125_preserves_all_rows_and_new_object(self):
  with self.finalizer_fixture() as (obj,sources,objects,runtime,generated,saved):
   self.assertTrue(self.finalize_fixture(obj))
   self.assertEqual(len(obj.report["restored_accepted_objects"]),125)
   self.assertEqual(obj.report["final_input_integrity_errors"],[])
   self.assertFalse(obj.report["canonical_pool_admission"])
   row=obj.report["generated_objects_preserved"][0]
   self.assertEqual((obj.evidence/row["path"]).read_bytes(),generated.read_bytes())
   self.assertTrue(row["component_accepted"]);self.assertEqual(len(saved),1)
 def test_finalizer124_rejected(self):
  with self.finalizer_fixture(124) as (obj,*_):
   self.assertFalse(self.finalize_fixture(obj));self.assertEqual(obj.report["accepted_modules"],[])
 def test_finalizer126_rejected(self):
  with self.finalizer_fixture(126) as (obj,*_):
   self.assertFalse(self.finalize_fixture(obj));self.assertEqual(obj.report["accepted_modules"],[])
 def test_finalizer_changed_provider_object_rejected(self):
  with self.finalizer_fixture() as (obj,sources,objects,*_):
   self.change_exact_file(objects[-1]);self.assertFalse(self.finalize_fixture(obj))
   self.assertTrue(any(x.startswith("provider_changed:") for x in obj.report["final_input_integrity_errors"]))
 def test_finalizer_changed_provider_source_rejected(self):
  with self.finalizer_fixture() as (obj,sources,*_):
   self.change_exact_file(sources[-1]);self.assertFalse(self.finalize_fixture(obj))
   self.assertTrue(any(x.startswith("provider_source_changed:") for x in obj.report["final_input_integrity_errors"]))
 def test_finalizer_changed_runtime_rejected(self):
  with self.finalizer_fixture() as (obj,sources,objects,runtime,*_):
   self.change_exact_file(runtime);self.assertFalse(self.finalize_fixture(obj))
   self.assertTrue(any(x.startswith("runtime_changed:") for x in obj.report["final_input_integrity_errors"]))
 def test_finalizer_changed_target_input_rejected(self):
  with self.finalizer_fixture() as (obj,*_):
   self.change_exact_file(obj.work/"source"/self.spec["audit_path"])
   self.assertFalse(self.finalize_fixture(obj))
   self.assertTrue(obj.report["final_input_integrity_errors"])
 def test_finalizer_changed_archive_rejected(self):
  with self.finalizer_fixture() as (obj,sources,objects,runtime,generated,*_):
   target=obj.evidence/"objects"/self.O.module_path(self.spec["module"],".olean")
   target.parent.mkdir(parents=True);target.write_bytes(b"different archived object")
   self.assertFalse(self.finalize_fixture(obj))
   self.assertTrue(any(x.startswith("archived_new_object_changed:") for x in obj.report["final_input_integrity_errors"]))
if __name__=="__main__":unittest.main(verbosity=2)
