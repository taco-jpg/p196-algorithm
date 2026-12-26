#!/usr/bin/env python3
"""Prepare exact immutable Git objects; no provider or subject calls."""
import hashlib
import json
from pathlib import Path

WORK = Path('/workspace/scratch/41adaf5a294f')
BASE = WORK / 'cache_trace_elaboration_repair1_ops'
P = BASE / 'construction_0001/packet'
OUT = BASE / 'publication_preparation_0001'
OUT.mkdir(exist_ok=False)
LANE = 'reproduction/actual196_native_acceptance_cache_trace_41ada'
PREFIX = LANE + '/elaboration_repair1_compile'
EVIDENCE_PREFIX = LANE + '/elaboration_repair1_compile_evidence'
PARENT = 'fcbbb5e3ff3d5d94fd8e0a880ebb896e05914b0a'
BASE_TREE = '137d7b2327a34e7eb1fbe5796980b96931119aed'
DONOR = '541787689f498659ccad891c61a189a95e0f5f2e'

def need(condition, message):
    if not condition:
        raise ValueError(message)

def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(('blob '+str(len(raw))+'\0').encode()+raw).hexdigest()}

def write(name, value):
    raw = (json.dumps(value,indent=2)+'\n').encode()
    with (OUT/name).open('xb') as f:
        f.write(raw)
    return raw

def metadata(name):
    a=json.loads((BASE/'provider_receipts'/name).read_bytes())
    if a.get('status') == 'fulfilled': a=a['value']
    need(a.get('isError') is False,'Successful retained tree metadata')
    a=json.loads(a['structuredContent']['content'])
    need(a['truncated'] is False,'Complete retained tree metadata')
    return a

known={}
def known_row(row, origin):
    identity={k:row[k] for k in ['bytes','sha256','git_blob']}
    previous=known.get(row['git_blob'])
    need(previous is None or previous['identity']==identity,'Existing identity consistent')
    if previous is None: known[row['git_blob']]={'identity':identity,'origins':[]}
    if origin not in known[row['git_blob']]['origins']:known[row['git_blob']]['origins'].append(origin)

prior=json.loads((WORK/'cache_trace_completion_preparation/immutable_publication_0001/publication_plan.json').read_bytes())
for row in prior['paths']:known_row(row,{'commit':DONOR,'path':row['path'],'scope':'Accepted actual immutable source publication'})
source_manifest=json.loads((BASE/'inputs/raw/source_manifest.json').read_bytes())
for row in source_manifest['files']:
    known_row(row,{'commit':'55fad87143d7cd0fe4d85c64d5f539a6b3f41c70',
        'path':LANE+'/source_elaboration_repair_0001/'+row['path'],'scope':'Root accepted source preparation'})
for file in (BASE/'inputs/raw').iterdir():
    if not file.is_file():continue
    source_name={'source_review_request.json':'review_request.json'}.get(file.name,file.name)
    commit=PARENT if file.name=='source_api_review.json' else '55fad87143d7cd0fe4d85c64d5f539a6b3f41c70'
    prefix=LANE+'/root_elaboration_repair1_source_api' if file.name=='source_api_review.json' else LANE+'/source_elaboration_repair_0001'
    known_row(pin(file.read_bytes()),{'commit':commit,'path':prefix+'/'+source_name,'scope':'Exact recovered existing connector raw'})
peer=WORK/'cache_trace_complete_peer_review/publication_binding_0002'
for name in ['independent_hosted_review.json','independent_owned_decoder_review.json']:
    known_row(pin((peer/name).read_bytes()),{'commit':'e4e75062621ebfaaf3dae6db9c78d7530e7bb7b1',
        'path':LANE+'/reviews/'+name,'scope':'Accepted actual source-bound review publication'})

manifest=json.loads((P/'source_manifest.json').read_bytes())
input_binding={
    'schema':'p196-cache-trace-repair1-publication-input-binding-v1',
    'publication_parent':PARENT,'publication_base_tree':BASE_TREE,
    'accepted_operations_source_commit':DONOR,
    'accepted_operations_reviews_commit':'e4e75062621ebfaaf3dae6db9c78d7530e7bb7b1',
    'repair_source_commit':'55fad87143d7cd0fe4d85c64d5f539a6b3f41c70',
    'accepted_Root_API_commit':PARENT,
    'source_manifest':pin((P/'source_manifest.json').read_bytes()),
    'actual_checkout_tree':'03712ca326d699fe354f4c2f8b1d1116023fec7d',
    'exact_nonlocal_alias_count':39,'five_former_support_gaps_remain_resolved':True,
    'all_prior_source_and_review_histories_preserved':True,
    'publication_scope':'Add only new source packet and new pure-data derivation evidence; no refs, main or workflows',
    'actual_compile_receipt':None,'actual_object':None,'execution_authorized':False,
    'subject_calls':0,'decoder_calls':0,'compiler_calls':0,'old_validator_replays':0,'original_intake_calls':0,
    'P196':'UNRESOLVED'}
write('input_binding.json',input_binding)
paths=[]
for file in sorted(p for p in P.rglob('*') if p.is_file()):
    paths.append({'path':PREFIX+'/'+str(file.relative_to(P)),**pin(file.read_bytes()),
        'local_path':str(file),'body_kind':'exact_local_raw'})
for row in manifest['files']:
    if not (P/row['path']).is_file():
        need(row['git_blob'] in known,'Existing remote body must have prior actual custody')
        paths.append({'path':PREFIX+'/'+row['path'],**{k:row[k] for k in ['bytes','sha256','git_blob']},
            'local_path':None,'body_kind':'exact_existing_published_alias'})
evidence_files={
    'input_binding.json':OUT/'input_binding.json',
    'constructor.py.txt':BASE/'construction_attempt_0001/constructor.py.txt',
    'construction_attempt_receipt.json':BASE/'construction_attempt_0001/receipt.json',
    'construction_receipt.json':BASE/'construction_0001/construction_receipt.json',
    'metadata_derivations.json':BASE/'construction_0001/evidence/metadata_derivations.json',
    'digest_paths.json':BASE/'construction_0001/evidence/digest_paths.json',
    'new_author_comparisons.json':BASE/'author_delta_checks_0001/comparisons.json',
    'new_author_comparison_source.py.txt':BASE/'author_delta_checks_0001/checker.py.txt',
    'repair1_source_binding_block.py.txt':BASE/'metadata/repair1_source_binding_block.py.txt',
    'checkout_tree_preparation_source.py.txt':BASE/'prepare_checkout_tree.py',
    'checkout_tree_preparation.json':BASE/'checkout_tree_preparation.json',
    'checkout_tree_create.json':BASE/'provider_receipts/checkout_tree_create.json',
    'checkout_tree_readback.json':BASE/'provider_receipts/checkout_tree_readback.json'}
for name,file in evidence_files.items():
    paths.append({'path':EVIDENCE_PREFIX+'/'+name,**pin(file.read_bytes()),
        'local_path':str(file),'body_kind':'exact_local_raw'})
paths.sort(key=lambda r:r['path'])
need(len(paths)==len({r['path'] for r in paths}),'Unique publication paths')
unique={}
for row in paths:
    sha=row['git_blob']
    if sha not in unique:
        unique[sha]={k:row[k] for k in ['bytes','sha256','git_blob','local_path']}
        unique[sha].update(paths=[],decision='REUSE_EXACT_EXISTING_GIT_BLOB' if sha in known else 'CREATE_EXACT_NEW_BLOB_ONCE',
            prior_publication=known[sha]['origins'] if sha in known else None)
    need(all(unique[sha][k]==row[k] for k in ['bytes','sha256','git_blob']),'Consistent unique blob identity')
    unique[sha]['paths'].append(row['path'])
    if unique[sha]['local_path'] is None and row['local_path'] is not None:unique[sha]['local_path']=row['local_path']
for row in unique.values():
    need(row['decision']!='CREATE_EXACT_NEW_BLOB_ONCE' or row['local_path'] is not None,'Every new raw is retained')

def tree_hash(entries):
    rows=sorted(entries,key=lambda r:(r['path']+('/' if r['type']=='tree' else '')).encode())
    body=b''.join((('40000' if r['type']=='tree' else r['mode'])+' '+r['path']+'\0').encode()+bytes.fromhex(r['sha']) for r in rows)
    return hashlib.sha1(('tree '+str(len(body))+'\0').encode()+body).hexdigest()

def subtree(rows,prefix):
    trie={}
    for r in rows:
        relative=r['path'][len(prefix)+1:]
        node=trie
        bits=relative.split('/')
        for part in bits[:-1]:node=node.setdefault(part,{})
        need(bits[-1] not in node,'No file-directory collision')
        node[bits[-1]]=r['git_blob']
    def walk(node):
        entries=[{'path':name,'mode':'040000' if isinstance(v,dict) else '100644',
                  'type':'tree' if isinstance(v,dict) else 'blob','sha':walk(v) if isinstance(v,dict) else v}
                 for name,v in node.items()]
        return tree_hash(entries)
    return walk(trie)

packet_tree=subtree([r for r in paths if r['path'].startswith(PREFIX+'/')],PREFIX)
evidence_tree=subtree([r for r in paths if r['path'].startswith(EVIDENCE_PREFIX+'/')],EVIDENCE_PREFIX)
lane_meta=metadata('Root_API_lane_tree.json')
repro_meta=metadata('Root_API_reproduction_tree.json')
root_meta=metadata('Root_API_root_tree.json')
need(root_meta['sha']==BASE_TREE,'Exact base tree')
def altered_tree(meta, replacements):
    entries=[{k:r[k] for k in ['path','mode','type','sha']} for r in meta['tree']]
    before={r['path']:r for r in entries}
    for name,sha in replacements.items():
        before[name]={'path':name,'mode':'040000','type':'tree','sha':sha}
    return tree_hash(list(before.values()))
lane_tree=altered_tree(lane_meta,{'elaboration_repair1_compile':packet_tree,'elaboration_repair1_compile_evidence':evidence_tree})
repro_tree=altered_tree(repro_meta,{'actual196_native_acceptance_cache_trace_41ada':lane_tree})
root_tree=altered_tree(root_meta,{'reproduction':repro_tree})
new=[r for r in unique.values() if r['decision']=='CREATE_EXACT_NEW_BLOB_ONCE']
result={'schema':'p196-cache-trace-elaboration-repair1-immutable-publication-plan-v1',
    'repository':'taco-jpg/p196-algorithm','parent_commit':PARENT,'base_tree':BASE_TREE,
    'source_prefix':PREFIX,'evidence_prefix':EVIDENCE_PREFIX,
    'counts':{'logical_paths':len(paths),'local_paths':sum(r['local_path'] is not None for r in paths),
        'nonlocal_exact_aliases':sum(r['local_path'] is None for r in paths),
        'unique_blobs':len(unique),'logical_bytes':sum(r['bytes'] for r in paths),
        'unique_bytes':sum(r['bytes'] for r in unique.values()),'existing_unique_blobs':len(unique)-len(new),
        'new_unique_blobs':len(new),'new_unique_bytes':sum(r['bytes'] for r in new)},
    'paths':paths,'unique_blobs':sorted(unique.values(),key=lambda r:r['git_blob']),
    'computed_trees':{'source':packet_tree,'evidence':evidence_tree,'lane':lane_tree,'reproduction':repro_tree,'root':root_tree},
    'computed_identities_are_not_actual_publication':True,'actual_new_tree':None,'actual_new_commit':None,
    'all_parent_tree_entries_preserved':True,'source_only':True,'execution_authorized':False,
    'actual_compile_receipt':None,'actual_object':None,'ref_mutations':0,'P196':'UNRESOLVED'}
body=write('publication_plan.json',result)
write('plan_pin.json',pin(body))
print(json.dumps({'plan':pin(body),'counts':result['counts'],'computed_trees':result['computed_trees']},indent=2))
