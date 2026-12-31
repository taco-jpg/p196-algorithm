"""Literal old124 authority, plus an explicit target-only proof normalization."""
import copy,importlib.util
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 d=C['native_source_repair'];q=W/'controls/provider_authority_original.py'
 exact(q.read_bytes(),d['original_provider_authority'])
 spec=importlib.util.spec_from_file_location('p196_621_historical_provider_authority',q);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 oldC=copy.deepcopy(C);oldC['targets'][0]['source']=d['historical_source']
 m.verify_provider_authority(oldC,P,W,R,L,K,exact,need,sha,pin)
 norm=lambda x:{k:x[k] for k in ('bytes','sha256','git_blob')}
 need(norm(C['targets'][0]['source'])==norm(d['selected_source']),'explicit target-only normalized source')
 exact((W/'input/native_repair/failed_source.lean').read_bytes(),d['historical_source'])
 need(C['targets'][0]['imports']==oldC['targets'][0]['imports'] and C['targets'][0]['audit']==oldC['targets'][0]['audit'],'imports/audit unchanged across proof normalization')
