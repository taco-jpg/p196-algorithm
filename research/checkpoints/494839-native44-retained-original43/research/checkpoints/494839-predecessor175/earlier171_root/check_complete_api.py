"""Verify the newly supplied full75 API packet; no Lean or finite evaluation."""
from pathlib import Path
import hashlib
import json
import re

P=Path('/dev/shm/semantic_preimage171_earlier_closure/generated')
O=Path('/dev/shm/root_earlier171_peer')
checks=[]
def pin(b):
    return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
def ck(name,v):
    checks.append(dict(name=name,pass_=bool(v)))
    if not v: raise AssertionError(name)
def get(n): return json.loads((P/n).read_text())

source_index=get('COMPLETE_SOURCE_INDEX.json')
api=get('COMPLETE_API_INDEX.json')
own=get('DECLARATIONS.json')
generic=get('GENERIC_CALLED_API.json')
old=get('OLD_FINITE_CALLED_API.json')
graph=get('IMPORTS_AND_QUALIFICATIONS.json')
for name,expected in [('COMPLETE_SOURCE_INDEX.json',api['source_index']),('DECLARATIONS.json',api['own_declarations']['whole']),('GENERIC_CALLED_API.json',{k:api['generic_and_actual_called'][k] for k in ('git_blob','bytes','sha256')}),('OLD_FINITE_CALLED_API.json',{k:api['inherited_finite_called'][k] for k in ('git_blob','bytes','sha256')})]:
    ck('whole packet '+name,pin((P/name).read_bytes())==expected)
cache={}
for label,data,total in [('own',own,739),('generic',generic,48),('inherited',old,191)]:
    ck(label+' exact declaration count',len(data['records'])==total)
    for r in data['records']:
        path=P/r['source_file']
        raw=cache.setdefault(str(path),path.read_bytes())
        name=label+':'+r['qualified_name']
        ck('exact source '+name,pin(raw)==r['source'])
        ck('complete byte span '+name,raw[r['start_byte']:r['end_byte']].decode()==r['full'])
        ck('complete type body '+name,r['type']+r['separator']+r['body']==r['full'])
        for part in ('full','type','body'):
            ck(part+' identity '+name,pin(r[part].encode())==r[part+'_pin'])
ck('75 current sources',len(source_index['records'])==75)
ck('344 exact print commands',sum(len(r['source_prints']) for r in source_index['records'])==344)
for r in source_index['records']:
    raw=(P/r['path']).read_bytes(); text=raw.decode()
    ck('current source '+r['module'],pin(raw)==r['pin'])
    ck('current status '+r['module'],r['status']=='SOURCE_ONLY_NOT_INVOKED')
    ck('current printed endpoints '+r['module'],re.findall(r'^#print axioms (.+)$',text,re.M)==r['source_prints'])
    ck('no proof bypass '+r['module'],re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',re.sub(r'/\-.*?\-/|--[^\n]*','',text,flags=re.S)) is None)
nodes={r['module']:r for r in graph['records']}
ck('863 unique source graph nodes',len(nodes)==len(graph['records'])==863)
ck('75 current graph nodes remain source only',sum(r['status']=='CURRENT_SOURCE_ONLY_NOT_INVOKED' for r in nodes.values())==75)
ck('qualification graph not native readiness',graph['status']=='SOURCE_GRAPH_ONLY_NOT_NATIVE_READINESS')
ck('zero unresolved identity hidden',graph['unresolved_imports']==[] and graph['missing_source_identity']==[])
for r in source_index['records']:
    n=nodes[r['module']]
    ck('same current graph imports '+r['module'],n['imports']==r['imports'])
ck('explicit historical repair warning',any('Scaffold' in q and 'future explicit executable binding' in q for q in graph['qualifications']))
report=dict(schema='p196-earlier171-root-full-api-comparison-v1',status='PASS_SOURCE_API_IDENTITY_NOT_NATIVE_VERIFICATION',checks=checks,check_count=len(checks),own_declarations=739,generic_called_apis=48,inherited_finite_apis=191,current_sources=75,prints=344,graph_modules=863,prior_structural_comparison='4a9bd5d1ddd7fbcc7c658bb29bf399a4736e3dd9',prior_structural_replayed=False,Lean_invocations=0,finite_evaluations=0)
(O/'COMPLETE_API_COMPARISON.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],checks=len(checks),report=pin((O/'COMPLETE_API_COMPARISON.json').read_bytes()))))
