#!/usr/bin/env python3
"""Check new publication metadata only; no source or original intake evaluation."""
import hashlib
import json
from pathlib import Path

B=Path('/workspace/scratch/41adaf5a294f/cache_trace_elaboration_repair1_ops')
O=B/'publication_0001'
P=json.loads((B/'publication_preparation_0002/publication_plan.json').read_bytes())

def value(path):
    r=json.loads(path.read_bytes())
    if 'status' in r and r['status']=='fulfilled':r=r['value']
    assert r.get('isError') is False
    return json.loads(r['structuredContent']['content'])

def pin(body):
    return {'bytes':len(body),'sha256':hashlib.sha256(body).hexdigest(),
            'git_blob':hashlib.sha1(('blob '+str(len(body))+'\0').encode()+body).hexdigest()}

checks=[]
def check(name,ok):
    checks.append({'name':name,'pass':bool(ok)})

r={name:value(O/'readback'/(name+'.json')) for name in
   ['commit','root_tree','reproduction_tree','lane_tree','source_tree','evidence_tree']}
check('new immutable commit exact tree and sole parent',
      r['commit']['sha']=='9856103a72eda92b0d71a9c72c93ad390d2cc312' and
      r['commit']['tree']['sha']==P['computed_trees']['root'] and
      [x['sha'] for x in r['commit']['parents']]==[P['parent_commit']])
for name,key in [('root_tree','root'),('reproduction_tree','reproduction'),('lane_tree','lane'),
                 ('source_tree','source'),('evidence_tree','evidence')]:
    check('actual untruncated '+name,r[name]['sha']==P['computed_trees'][key] and r[name]['truncated'] is False)
for name,base_name,exceptions,additions in [
    ('root_tree','Root_API_root_tree.json',{'reproduction'},{'reproduction':P['computed_trees']['reproduction']}),
    ('reproduction_tree','Root_API_reproduction_tree.json',{'actual196_native_acceptance_cache_trace_41ada'},
     {'actual196_native_acceptance_cache_trace_41ada':P['computed_trees']['lane']}),
    ('lane_tree','Root_API_lane_tree.json',set(),{'elaboration_repair1_compile':P['computed_trees']['source'],
      'elaboration_repair1_compile_evidence':P['computed_trees']['evidence']})]:
    old={x['path']:x for x in value(B/'provider_receipts'/base_name)['tree']}
    actual={x['path']:x for x in r[name]['tree']}
    retained=all(k in actual and all(actual[k][f]==row[f] for f in ['mode','type','sha'])
                 for k,row in old.items() if k not in exceptions)
    exact=set(actual)==set(old)|set(additions) and all(actual[k]['sha']==v for k,v in additions.items())
    check('new '+name+' preserves all inherited entries',retained and exact)
actual={}
for key,prefix in [('source_tree',P['source_prefix']),('evidence_tree',P['evidence_prefix'])]:
    for row in r[key]['tree']:
        if row['type']=='blob':actual[prefix+'/'+row['path']]=row
check('new publication has exactly 216 declared blob paths',set(actual)=={x['path'] for x in P['paths']} and len(actual)==216)
for row in P['paths']:
    a=actual.get(row['path'],{})
    check('new exact published path '+row['path'],a.get('mode')=='100644' and
          a.get('type')=='blob' and a.get('sha')==row['git_blob'] and a.get('size')==row['bytes'])
blobs=[]
for path in sorted((O/'blob_receipts').iterdir()):
    receipt=json.loads(path.read_bytes())
    blobs.append(receipt)
check('exact 52 unique new blob receipts retained',len(blobs)==52 and
      len({x['expected']['git_blob'] for x in blobs})==52 and
      all(x['result'].get('isError') is False and x['result']['structuredContent']['sha']==x['expected']['git_blob'] for x in blobs))
result={
    'schema':'p196-cache-trace-repair1-publication-readback-v1',
    'status':'PASS_EXACT_NONACTIVATING_REPAIR1_SOURCE_PUBLICATION' if all(x['pass'] for x in checks) else 'FAILED_NEW_PUBLICATION_DELTA',
    'source_commit':r['commit']['sha'],'root_tree':r['root_tree']['sha'],
    'source_tree':r['source_tree']['sha'],'evidence_tree':r['evidence_tree']['sha'],
    'parent_commit':P['parent_commit'],'source_prefix':P['source_prefix'],'evidence_prefix':P['evidence_prefix'],
    'counts':P['counts'],'comparisons':len(checks),'passed':sum(x['pass'] for x in checks),
    'failed':sum(not x['pass'] for x in checks),'checks':checks,
    'author_source_delta_comparisons':340,'author_source_delta_replays':0,
    'publication_origin_metadata_corrections':2,'old_accepted_validator_replays':0,
    'source_manifest':pin((B/'construction_0001/packet/source_manifest.json').read_bytes()),
    'review_request':pin((B/'construction_0001/packet/review_request.json').read_bytes()),
    'plan':pin((B/'publication_preparation_0002/publication_plan.json').read_bytes()),
    'provider_calls':{'new_blob_creates':52,'new_tree_creates':2,'new_commit_creates':1,
        'exact_source_and_metadata_reads':25,'ref_mutations':0,'workflow_calls':0,
        'prior_original_fetches':0,'original_log_requests':0,'original_artifact_reads':0},
    'new_operations_review':None,'new_decoder_review':None,'Root_adoption':None,
    'actual_compile_source_commit':None,'actual_run_id':None,'actual_job_id':None,'actual_attempt':None,
    'actual_compile_receipt':None,'actual_object':None,'source_only':True,'execution_authorized':False,
    'subject_calls':0,'decoder_calls':0,'compiler_calls':0,'Lean_calls':0,'proof_calls':0,
    'P196':'UNRESOLVED'}
with (O/'publication_readback.json').open('x') as f:json.dump(result,f,indent=2);f.write('\n')
print(json.dumps({k:v for k,v in result.items() if k!='checks'},indent=2))
for c in checks:
    if not c['pass']:print(json.dumps(c))
