#!/usr/bin/env python3
"""Meaningful local-entry and provider-context regressions; no native subprocess."""
import copy,importlib.util,json,tempfile,unittest
from pathlib import Path
from unittest import mock
W=Path(__file__).resolve().parents[1]
S=importlib.util.spec_from_file_location("selected_local_adapter",W/"controls/local_adapter.py")
A=importlib.util.module_from_spec(S);S.loader.exec_module(A)
CONFIG_SHA="8658e5aa1c2a289ef68f1e0961c0dc2e42f64f6e0a193ecfee4de4e2ff4f71de"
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
if __name__=="__main__":unittest.main(verbosity=2)
