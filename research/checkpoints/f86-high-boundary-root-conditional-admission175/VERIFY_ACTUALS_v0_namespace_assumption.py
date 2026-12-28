from pathlib import Path
from decimal import Decimal as D
import json,hashlib,gzip,base64,re
ROOT=Path('/workspace/scratch')
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def jp(p):return json.loads(p.read_text())
def bind(p,b):assert pin(p.read_bytes())=={k:b[k] for k in ['bytes','sha256','git_blob_sha1','mode']},str(p)
def queries(src,log):
 text=src.read_text();ns=re.findall(r'^namespace (\S+)',text,re.M);names=re.findall(r'^#print axioms (\S+)',text,re.M)
 expected=[n if '.' in n else ns[0]+'.'+n for n in names];raw=log.read_text();pos=0;out=[]
 for name in expected:
  m=re.compile("'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(raw,pos)
  assert m,(name,pos);ax={x.strip() for x in (m[1] or '').split(',') if x.strip()};assert ax<={'propext','Classical.choice','Quot.sound'};pos=m.end();out.append({'name':name,'axioms':sorted(ax)})
 assert pos==len(raw) and 'sorryAx' not in raw
 return out
runtime=ROOT/'p196-manager365-native-recovery/runtime36';flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
future=ROOT/'audit-return40-future-ports51-alias-retry-0001/checked_packet';f=jp(future/'LEAN_VERIFICATION.json')
assert f['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and f['native_processes_started']==6 and f['accepted_parent_stages_rerun']==0
assert D(f['current_charge_seconds'])==sum(D(x['seconds']) for x in f['stages'])==D('97.883275998')
assert D(f['prior_consumed_seconds'])+D(f['current_charge_seconds'])==D(f['all_column50_seconds'])==D('1019.6252141409926')
for s in f['stages']:
 assert s['returncode']==0 and not s['timed_out'];bind(future/s['log'],s['log_binding']);bind(future/s['resource_file'],s['resource_binding']);assert jp(future/s['resource_file'])==s['resources']
 assert s['resources']['affinity']==[3] and s['input_postcheck']=={'input_objects':99,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}
 module=s['module'];src=future/'source'/(module+('Audit' if s['stage']=='literal_audit' else '')+'.lean')
 if s['stage']=='official_replay':assert s['command']==[str(runtime/'checker/.lake/build/bin/lean4checker'),module] and (future/s['log']).read_bytes()==b''
 else:
  assert s['command']==[str(runtime/'lean4/bin/lean'),*flags,*(['-o',str(future.parent/'objects'/(module+'.olean'))] if s['stage']=='compile' else []),src.name]
  qs=queries(src,future/s['log']);assert qs==s['query_reports']
  if s['label']=='03_literal_audit':assert not qs and len(re.findall(r'^example\b',src.read_text(),re.M))==2
 assert s['object']==f['generated_objects'][module]
for e in jp(future/'OBJECT_ENCODING.json')['objects']:
 b=(future/e['carrier']['path']).read_bytes();bind(future/e['carrier']['path'],e['carrier']);gz=base64.b64decode(b.strip(),validate=True);assert pin(gz)==e['compressed'];raw=gzip.decompress(gz);assert pin(raw)==e['object']==f['generated_objects'][e['module']];assert Path(e['original_local_object']).read_bytes()==raw
fr={'schema':1,'status':'PASS_ROOT_ACTUAL_SIX_STAGES','source_commit':f['source_commit'],'checked_commit':'1776c111689d6acb6e628f2719e9f8c4087c9f5b','stages':6,'objects':f['generated_objects'],'current_charge_seconds':f['current_charge_seconds'],'all_column50_seconds':f['all_column50_seconds'],'generic_literal_audit_empty_expected':True,'complete_object_roundtrips':2,'native_reruns':0,'P196':'UNDECIDED'}
(ROOT/'root468-future-checked-review175/ROOT_ACTUAL_REVIEW.json').write_text(json.dumps(fr,indent=2)+'\n')
print(json.dumps(fr))
