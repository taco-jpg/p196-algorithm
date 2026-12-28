from pathlib import Path
from decimal import Decimal as D
import json,hashlib,gzip,base64,re
ROOT=Path('/workspace/scratch')
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def jp(p):return json.loads(p.read_text())
def bind(p,b):assert pin(p.read_bytes())=={k:b[k] for k in ['bytes','sha256','git_blob_sha1','mode']},str(p)
def queries(src,log):
 text=src.read_text();ns=re.findall(r'^namespace (\S+)',text,re.M);names=re.findall(r'^#print axioms (\S+)',text,re.M)
 expected=[n if '.' in n else (ns[0]+'.' if ns else '')+n for n in names];raw=log.read_text();pos=0;out=[]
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
hp=ROOT/'root468-high-boundary-failure-review175/packet';h=jp(hp/'LEAN_VERIFICATION.json');dp=ROOT/'root468-high-boundary-data-review175/packet';delta=jp(dp/'NAMESPACE_EXPECTATION_DELTA.json');d=jp(dp/'SAVED_OUTPUT_DATA_REPORT.json')
assert h['status']=='WRAPPER_FAILED' and h['native_processes_started']==3 and h['accepted_parent_stages_rerun']==0
assert sum(D(x['seconds']) for x in h['stages'])==D(h['current_charge_seconds'])==D('155.096689046')
for s in h['stages']:
 assert s['returncode']==0 and not s['timed_out'];bind(hp/s['log'],s['log_binding'])
 res=jp(hp/(s['label']+'.resource.json'));assert res=={'affinity':[2],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]}
 if 'resource_binding' in s:bind(hp/(s['label']+'.resource.json'),s['resource_binding'])
 if s['stage']=='official_replay':assert (hp/s['log']).read_bytes()==b'' and s['command']==[str(runtime/'checker/.lake/build/bin/lean4checker'),s['module']]
 else:
  src=hp/'source'/(s['module']+('Audit' if s['stage']=='literal_audit' else '')+'.lean');qs=queries(src,hp/s['log']);assert len(qs)==4
  assert qs==d['audit_axiom_reports' if s['stage']=='literal_audit' else 'source_axiom_reports']
  bind(src,d['audit' if s['stage']=='literal_audit' else 'source'])
actual_ns=re.findall(r'^namespace (\S+)',(hp/'source/NormalSixteenMatchedReturnHighBoundaryAudit.lean').read_text(),re.M)[0]
assert actual_ns==delta['actual_frozen_audit_namespace'] and delta['after']==[n.replace(delta['old_expected_namespace'],actual_ns,1) for n in delta['before']]
runner=(hp/'verify_three_stages.py').read_text();parser=runner[runner.index('def axiom_reports('):runner.index('\ndef ',runner.index('def axiom_reports(')+1)].strip()
assert parser==(dp/'reference/ORIGINAL_WRAPPER_AXIOM_PARSER.py.txt').read_text().strip()
assert delta['before'][0] in h['wrapper_error']['message']
assert 'wait_seconds' not in h['stages'][2] and 'child_cpu_delta' not in h['stages'][2]
enc=jp(hp/'OBJECT_ENCODING.json');parts=[]
for row in enc['ordered_parts']:bind(hp/row['file'],row);parts.append((hp/row['file']).read_bytes().strip())
gz=base64.b64decode(b''.join(parts),validate=True);assert pin(gz)==enc['gzip'];raw=gzip.decompress(gz);assert pin(raw)==enc['raw_object']==h['generated_objects']['NormalSixteenMatchedReturnHighBoundary']==d['same_object']
obj=ROOT/'cap-normal-sixteen-matched-return-high-boundary-first-native-0001/objects/NormalSixteenMatchedReturnHighBoundary.olean';assert obj.read_bytes()==raw
assert all(s['object']==d['same_object'] for s in h['stages'][:2])
assert d['current_component_charge_seconds']=='155.096689046' and d['parent_total_separate_seconds']=='87.721599706' and not d['cost_reset'] and d['native_reruns']==0
hr={'schema':1,'status':'PASS_ROOT_SAVED_ACTUALS_WITH_DATA_ONLY_NAMESPACE_CORRECTION','original_wrapper_status':'WRAPPER_FAILED','original_failure':'4e97edef154418ea75085932e242934df2717987','corrected_data':'ae5b173422e66a9fd2aba8d10bfea3e325078064','three_actual_commands_rc0':True,'same_object':d['same_object'],'eight_full_log_axiom_reports':True,'audit_namespace':actual_ns,'parser_body_exact':True,'object_segments':27,'audit_wait_start_and_cpu':'UNKNOWN_NOT_SAVED','current_charge_seconds':'155.096689046','native_reruns':0,'root_prior_control_review_missed_actual_audit_namespace_join':True,'P196':'UNDECIDED'}
(ROOT/'root468-high-boundary-data-review175/ROOT_ACTUAL_REVIEW.json').write_text(json.dumps(hr,indent=2)+'\n');print(json.dumps(hr))
ap=ROOT/'uniform-lower-ancestor-filter-first-failure174/packet';a=jp(ap/'LEAN_VERIFICATION.json');assert a['status']=='FAILED' and a['native_processes_started']==1 and a['accepted_parent_stages_rerun']==0 and a['generated_objects']=={}
s=a['stages'][0];assert s['returncode']==1 and not s['timed_out'] and s['object'] is None;bind(ap/s['log'],s['log_binding']);bind(ap/s['resource_file'],s['resource_binding']);assert jp(ap/s['resource_file'])==s['resources']
log=(ap/s['log']).read_text();lines=re.findall(r'LowerLongExitAncestorFilter\.lean:(\d+):\d+: error:',log);assert {'90','152','317','332'}<=set(lines)
assert D(a['prior_full_history_lower_bound_seconds'])+D(a['current_full_wrapper_seconds'])==D(a['full_history_cost_lower_bound_seconds'])==D('832.00232754599588')
assert D('509.04536259299588')+D(a['current_comparable_native_seconds'])==D(a['comparable_native_history_seconds'])==D('564.53848449399588')
obj=ROOT/'uniform-lower-ancestor-filter-native-preparation173/objects/LowerLongExitAncestorFilter.olean';assert not obj.exists()
ar={'schema':1,'status':'PASS_ROOT_REJECTED_FAILURE_CUSTODY','candidate':'436a37b74dd05ede0d3ec6649caedad14baf05e8','compile_rc':1,'error_lines':lines,'object_absent':True,'later_stages_started':0,'current_full_wrapper_seconds':a['current_full_wrapper_seconds'],'full_history_seconds':a['full_history_cost_lower_bound_seconds'],'native_history_seconds':a['comparable_native_history_seconds'],'native_reruns':0,'P196':'UNDECIDED'}
(ROOT/'root468-ancestor-failure-review175/ROOT_ACTUAL_REVIEW.json').write_text(json.dumps(ar,indent=2)+'\n');print(json.dumps(ar))
