#!/usr/bin/env python3
"""Read-only independent installed-tree and generated-workflow correspondence."""
import ast
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import subprocess
import yaml

BASE=Path('resume06-positive-review')
conditions=0
def need(value,label):
    global conditions
    conditions+=1
    if not value:raise ValueError(label)
def pin(raw):
    return {'bytes':len(raw),'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'sha256':hashlib.sha256(raw).hexdigest()}
def pairs(values):
    out={}
    for key,value in values:
        need(key not in out,'Unique complete JSON fields');out[key]=value
    return out
def parsed(raw):return json.loads(raw,object_pairs_hook=pairs,parse_constant=lambda x:(_ for _ in ()).throw(ValueError(x)))
def whole(path,git):
    raw=Path(path).read_bytes();need(pin(raw)['git_blob']==git,'Whole '+str(path));return raw,parsed(raw)
araw,a=whole(BASE/'ACTUAL.json','46db6479dea127df33f560136d92e68109bb6489')
rraw,r=whole('resume06-root-rendered/RENDER.json','29deeb71d6dfeb1bdba318f0a74b68344115746f')
pr,p=whole(BASE/'results-corrected/RESULT.json','2a6f23ae4fd363ee2c49b9b78f87d6f92781693a')
craw,counter=whole('resume06-root-selection/COUNTER_SELECTION.json','4ee5ebd28053f0cebbd3a36ffb6a9301de810a34')
need(a['schema']=='p196.resume06.actual-installation.v1' and a['status']=='ACTUAL_UNATTACHED235A_READ_BACK','Exact installed record')
need(a['render']==pin(rraw) and a['selected_Root']==p['Root'] and a['independent_source_review']==p['independent_source_review']
     and a['counter_selection']==pin(craw),'Exact prior independently reproduced render/selection')
need(a['source']==r['source'] and a['actual']=={'commit':'2306d3c79073aa0599488a850605c501442c1e2c',
     'tree':r['target']['tree'],'files':r['target']['files'],'ordered_parents':r['target']['ordered_parents']},'Exact actual commit/parents/tree')
need(a['counts']=={'A':235,'M':0,'D':0,'affected_directories':17,'prior_leaves_inverse':28955},'Exact whole actual domain')
need(a['whole_old_leaf_preservation']==r['whole_native_inverse'],'Whole prior leaf inverse correspondence')
need(a['static_whole_custody']['git_blob']=='898bb0826bbf468f162660a048043c711c809c3b','Reused whole static source custody')
for k in ('branch_updated','native_execution','official_kernel_replay','whole_repository_native_acceptance'):
    need(a[k] is False,'No unperformed outcome '+k)
def normalize(row):
    return {k:row[k] for k in ('path','mode','type','sha') if k in row}|({'size':row['size']} if row['type']=='blob' else {})
def tree_hash(rows):
    sorted_rows=sorted(rows,key=lambda v:(v['path']+('/' if v['type']=='tree' else '\0')).encode())
    body=b''
    for v in sorted_rows:
        need(v['type'] in ('tree','blob') and re.fullmatch('[0-9a-f]{40}',v['sha']) is not None,'Exact native child identity')
        if v['type']=='blob':need(type(v['size']) is int and v['size']>=0 and v['mode'] in ('100644','100755','120000'),'Sized actual blob')
        else:need(v['mode']=='040000','Exact actual directory mode')
        body+=('40000' if v['type']=='tree' else v['mode']).encode()+b' '+v['path'].encode()+b'\0'+bytes.fromhex(v['sha'])
    return hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
expected={f['path']:f for f in r['native_frames']}
seen={};row_count=0;blob_count=0
for f in a['complete_native_frames']:
    name=f['path'];need(name not in seen and name in expected,'Unique selected actual frame')
    obs=f['observed'];raw=obs['complete_provider_utf8'].encode();v=parsed(raw)
    need(pin(raw)==obs['identity'] and v==obs['parsed'],'Whole actual provider bytes')
    need(v['truncated'] is False and f['expected']==expected[name]['after'],'Complete expected provider correspondence')
    rows=[normalize(x) for x in v['tree']]
    need(rows==f['expected']['tree'] and v['sha']==f['expected']['sha'],'Every actual sized row literal')
    need(tree_hash(rows)==v['sha'],'Actual native tree hash')
    seen[name]=v;row_count+=len(rows);blob_count+=sum(x['type']=='blob' for x in rows)
need(set(seen)==set(expected) and len(seen)==17,'All17 actual provider frames')
for name,v in seen.items():
    if not name:continue
    parent,_,leaf=name.rpartition('/')
    need(parent in seen and any(x['path']==leaf and x['type']=='tree' and x['sha']==v['sha']
         for x in seen[parent]['tree']),'Actual root-to-leaf native linkage')
need(seen['']['sha']==a['actual']['tree'],'Actual root identity')
cp=a['actual_commit'];cpraw=cp['complete_provider_utf8'].encode();commit=parsed(cpraw)
need(pin(cpraw)==cp['identity'] and commit==cp['parsed'],'Whole actual commit provider')
need(commit['sha']==a['actual']['commit'] and commit['tree']['sha']==a['actual']['tree']
     and [x['sha'] for x in commit['parents']]==a['actual']['ordered_parents'],'Actual ordered commit ancestry')
need(commit['verification']['payload'] is None,
     'API provider does not claim a raw commit payload; ordered ancestry and tree are checked above')

class UniqueLoader(yaml.BaseLoader):pass
def yaml_map(loader,node,deep=False):
    rows=loader.construct_pairs(node,deep=deep);out={}
    for key,value in rows:need(key not in out,'Unique YAML key');out[key]=value
    return out
UniqueLoader.add_constructor(yaml.resolver.BaseResolver.DEFAULT_MAPPING_TAG,yaml_map)
workflow=Path(BASE/'results-corrected/workflow.yml').read_bytes()
need(pin(workflow)==r['workflow'] and len(workflow)<500000,'Exact generated bounded workflow bytes')
doc=yaml.load(workflow,Loader=UniqueLoader)
need(doc['on']['push']['branches']==['organization/physical-reorganization-checkpoint-35']
     and set(doc['on'])=={'push'} and doc['concurrency']['cancel-in-progress']=='false','Fixed push/branch/concurrency')
need(len(doc['jobs'])==32 and set(doc['jobs'])=={'retained','verify',*[f'common{i:02d}' for i in range(6,32)],*[f'tail{i}' for i in range(4)]},'Complete32 job DAG')
shells=0;python_blocks=0;checkout=0;checks=[]
for job_name,job in doc['jobs'].items():
    need(job['runs-on']=='ubuntu-24.04' and job['timeout-minutes']=='360','Literal job platform/upper bound')
    for step in job['steps']:
        if step.get('uses','').startswith('actions/checkout@'):
            checkout+=1;need(step['uses']=='actions/checkout@11d5960a326750d5838078e36cf38b85af677262'
                 and step['with']['persist-credentials']=='false','Exact checkout source and no retained credentials')
        if 'run' not in step:continue
        script=step['run'];completed=subprocess.run(['bash','-n'],input=script.encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=10)
        need(completed.returncode==0,'Generated shell syntax '+job_name+'/'+step.get('name',''))
        shells+=1;lines=script.splitlines();i=0
        while i<len(lines):
            match=re.search(r"<<'([A-Z][A-Z0-9_]*)'",lines[i])
            if match and ('python' in lines[i]):
                end=i+1
                while end<len(lines) and lines[end]!=match[1]:end+=1
                need(end<len(lines),'Complete inline Python heredoc')
                ast.parse('\n'.join(lines[i+1:end])+'\n');python_blocks+=1;i=end
            i+=1
    checks.append({'job':job_name,'steps':len(job['steps'])})
need(checkout==64,'Every source/control checkout parsed')
source_python=[]
source_input=parsed(Path('resume06-continuation/CALLER_INPUT.json').read_bytes())
for name,identity in source_input['static_files'].items():
    if not name.endswith('.py'):continue
    body=Path('resume06-continuation/package',name).read_bytes()
    need(pin(body)==identity,'Whole selected actual Python source '+name)
    ast.parse(body,filename=name);source_python.append(name)
need(len(source_python)>0,'Complete actual external Python commands parsed; no inline heredoc is invented')
result={'schema':'p196.resume06.independent-actual-installation.v1','status':'PASS_GENUINE_RENDER_AND_ACTUAL235A_ONLY',
        'conditions':conditions,'positive_render_review':pin(pr),'actual':pin(araw),'render':pin(rraw),
        'Root':p['Root'],'counter':pin(craw),'selected_source':p['source'],'installed':a['actual'],
        'changes':a['counts'],'native_provider_rows':row_count,'sized_blob_rows':blob_count,
        'complete_commit_provider':pin(cpraw),'raw_commit_object_reconstructed':False,
        'workflow':pin(workflow),'shell_syntax_blocks':shells,
        'inline_python_blocks':python_blocks,'external_Python_sources':source_python,
        'checkout_count':checkout,'jobs':checks,
        'prospective_counter_qualification':counter['qualification'],'native_acceptance':False,
        'original_endpoint_requests':0,'ref_writes':0,'activation':None}
out=BASE/'ACTUAL_RESULT.json'
with out.open('xb') as stream:stream.write((json.dumps(result,indent=2,sort_keys=True)+'\n').encode())
print(json.dumps({'status':result['status'],'conditions':conditions,'result':pin(out.read_bytes()),'rows':row_count,'blobs':blob_count,'shells':shells,'python':python_blocks},sort_keys=True))
