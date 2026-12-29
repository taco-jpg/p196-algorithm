import hashlib,json,re
from pathlib import Path
out=Path(__file__).parent
base=out.parent.parent
source=out/'JK.selected.lean';audit=out/'JK.audit.lean';raw=source.read_text()
def pin(p):
 n=p.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b);g.update(b)
 return dict(path=str(p),bytes=n,sha256=h.hexdigest(),git_blob=g.hexdigest())
assert pin(source)['git_blob']=='1ec4b81dc1185f105e2d37171d3f4a35babe39ce' and pin(audit)['git_blob']=='4bea0a21f634cb3af68eaf6aef193b6af590fadb'
imports=re.findall(r'^import\s+(\S+)',raw,re.M);assert len(imports)==3
roots={'P196.Direct196Nongrowth.ITwoPrefixesSixJParents':Path('/workspace/scratch/p196-387-I-six-J-native-v110/attempt2-public-delimiter'),'P196.Direct196Nongrowth.JSixPrefixesNongrowingKParents':Path('/workspace/scratch/p196-387-J-to-K-native-v110')}
rows=[]
for mod in imports:
 refs=sorted(set(re.findall(re.escape(mod)+r'\.([A-Za-z_][A-Za-z_0-9]*)',raw)))
 if mod not in roots:
  rows.append({'module':mod,'expected_source_path':mod.replace('.','/')+'.lean','expected_object_path':mod.replace('.','/')+'.olean','status':'EXACT_PARENT_SOURCE_AND_OBJECT_NOT_LOCATED_IN_BOUNDED_HELD_LOOKUP','referenced_declarations':refs,'native_qualification':'UNKNOWN_NOT_GLOBAL_ABSENCE','lookup':'Exact filename search under scratch found no named parent; current L SOURCE_INDEX does not supply this separate branch. Root requested immutable source pin from179 at14838.'});continue
 root=roots[mod];result=root/'RESULT.json';r=json.loads(result.read_text());assert r['module']==mod and r['status']=='THREEPASS_EXACT_SELECTED_TARGET' and all(x['status']=='PASS' for x in r['stages'])
 sp=pin(Path(r['selected']['source']['path']));ap=pin(Path(r['selected']['audit']['path']));op=pin(Path(r['outputs']['olean']['path']))
 assert sp['sha256']==r['selected']['source']['sha256'] and op['sha256']==r['outputs']['olean']['sha256']
 text=Path(sp['path']).read_text();publics=re.findall(r'^(?:theorem|def)\s+([^\s(:]+)',text,re.M)
 assert all(n in publics for n in refs)
 rows.append({'module':mod,'status':'EXACT_LOCAL_THREEPASS_OBJECT_AVAILABLE_NO_REPLAY','source':sp,'audit':ap,'object':op,'result':pin(result),'public_names':publics,'referenced_declarations':refs,'new_native_calls':0,'historical_selected_attempt_active_seconds':r['active_seconds'],'full_historical_accounting':'Retained in the owner native result/capsule, including any earlier failed attempt; no new cumulative total inferred here.'})
report={'schema':'direct386-exact-JK-original8-direct-import-frontier-v1','target_module':'P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSixteenthSeventeenthAncestors','target_source':pin(source),'target_audit':pin(audit),'public':'Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSixteenthSeventeenthAncestors.global_not_nine_three_nongrowing_zero_ten_sixteenth_seventeenth_ancestors','public_callers':['t','ell','W','d','e','g','hCommon','hK3'],'direct_imports':rows,'transitive_cone_status':'INCOMPLETE_UNTIL_EXACT_ORIGINAL8_PARENT_BODY_IS_SUPPLIED','no_L_graph_substitution':True,'held_L_graph_reference_only':'7159a3432e77e501969e861beb74695635d8c7ed','missing_direct_imports':[x['module'] for x in rows if 'NOT_LOCATED' in x['status']],'new_source_changes':0,'native_calls':0,'provider_or_classifier_replay':0,'global_absence_claim':False,'P196':'UNDECIDED'}
(out/'FRONTIER.json').open('x').write(json.dumps(report,indent=2)+'\n')
print(json.dumps({'frontier':pin(out/'FRONTIER.json'),'missing':report['missing_direct_imports'],'available':[{'module':x['module'],'object':x['object']['git_blob'],'result':x['result']['git_blob']} for x in rows if 'object' in x]}))
