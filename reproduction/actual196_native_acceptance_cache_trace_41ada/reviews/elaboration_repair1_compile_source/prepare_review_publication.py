"""Data-only immutable publication inventory and Git tree serialization."""
import base64
import hashlib
import json
from pathlib import Path
B=Path(__file__).resolve().parent
D=B.parent/'cache_trace_elaboration_repair1_independent_decoder'
OUT=B/'publication_0001'
OUT.mkdir(exist_ok=False)
PREFIX='reproduction/actual196_native_acceptance_cache_trace_41ada/reviews/elaboration_repair1_compile_source'
I=json.loads((B/'inputs/input_index.json').read_text())
IR={r['alias']:r for r in I['rows']}
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def jfile(p,v):p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
known=set()
authorplan=json.loads((B/IR['author/publication_preparation_0002/publication_plan.json']['retained_path']).read_text())
known.update(r['git_blob'] for r in authorplan['unique_blobs'])
for r in I['rows']:
 if r['alias'].startswith(('accepted_parent/','accepted_reviews/')):known.add(r['git_blob'])
oldmanifest=json.loads((B/IR['accepted_parent/source_manifest.json']['retained_path']).read_text())
known.update(r['git_blob'] for r in oldmanifest['files'])
rows=[]
def add(rel,p):
 data=p.read_bytes();pp=pin(data)
 rows.append({'path':rel,'local_path':str(p),**pp,'mode':'100644','type':'blob'})
for p in sorted(B.rglob('*')):
 if not p.is_file() or OUT in p.parents or '__pycache__' in p.parts:continue
 add(p.relative_to(B).as_posix(),p)
for p in sorted(D.rglob('*')):
 if p.is_file() and '__pycache__' not in p.parts:add('decoder/'+p.relative_to(D).as_posix(),p)
post=['publication_0001/','publication_preparation_0001/','publication_preparation_0002/']
singles={'HANDOFF.md','PEER_REQUEST.json','handoff_pins.json','check_publication_receipts.py','prepare_publication.py'}
for r in I['rows']:
 if not r['alias'].startswith('author/'):continue
 rel=r['alias'][7:]
 if rel in singles or any(rel.startswith(x) for x in post):add('author_postpublication/'+rel,B/r['retained_path'])
manifest={'schema':'p196-independent-cachetrace-repair1-review-manifest-v1','reviewed_commit':'9856103a72eda92b0d71a9c72c93ad390d2cc312','prefix':PREFIX,
 'files':[{k:r[k] for k in ('path','bytes','sha256','git_blob')} for r in rows],
 'manifest_excludes_itself':True,'all_new_review_support_preserved':True,'exact_input_aliases':303,'input_raw_bodies':253,
 'independent_comparisons':1773,'old_comparisons_replayed':0,'source_only':True,'execution_authorized':False,'P196':'UNRESOLVED'}
jfile(B/'review_manifest.json',manifest);add('review_manifest.json',B/'review_manifest.json')
if len({r['path'] for r in rows})!=len(rows):raise RuntimeError('Duplicate publication path')
unique={}
for r in rows:
 u=unique.setdefault(r['git_blob'],{k:r[k] for k in ('bytes','sha256','git_blob','local_path')})
 u.setdefault('paths',[]).append(r['path'])
 u['decision']='REUSE_EXACT_EXISTING_BLOB' if r['git_blob'] in known else 'CREATE_EXACT_NEW_BLOB_ONCE'
def treehash(entries):
 ss=sorted(entries,key=lambda r:(r['path']+('/' if r['type']=='tree' else '')).encode())
 body=b''.join((('40000' if r['type']=='tree' else r['mode'])+' '+r['path']).encode()+b'\0'+bytes.fromhex(r['sha']) for r in ss)
 return hashlib.sha1(b'tree '+str(len(body)).encode()+b'\0'+body).hexdigest()
nodes={}
for r in rows:
 parts=r['path'].split('/')
 for n in range(len(parts)):nodes.setdefault('/'.join(parts[:n]),{})
 nodes['/'.join(parts[:-1])][parts[-1]]={'path':parts[-1],'mode':'100644','type':'blob','sha':r['git_blob']}
computed={}
for path in sorted(nodes,key=lambda p:p.count('/')+bool(p),reverse=True):
 entries=list(nodes[path].values());sha=treehash(entries);computed[path]={'sha':sha,'entries':entries}
 if path:
  parent,_,name=path.rpartition('/');nodes[parent][name]={'path':name,'mode':'040000','type':'tree','sha':sha}
owned=computed['']['sha']
def modified_base(filename,name,sha):
 o=json.loads((B/'provider'/filename).read_text())
 if o.get('truncated'):raise RuntimeError('Truncated base tree')
 e=[{k:x[k] for k in ('path','mode','type','sha')} for x in o['tree'] if x['path']!=name]
 e.append({'path':name,'mode':'040000','type':'tree','sha':sha})
 return {'old':o['sha'],'sha':treehash(e),'entries':e}
base_reviews=modified_base('publication_base_reviews.json','elaboration_repair1_compile_source',owned)
base_lane=modified_base('lane.json','reviews',base_reviews['sha'])
base_rep=modified_base('reproduction.json','actual196_native_acceptance_cache_trace_41ada',base_lane['sha'])
base_root=modified_base('root.json','reproduction',base_rep['sha'])
plan={'schema':'p196-independent-cachetrace-repair1-immutable-publication-plan-v1','repository':'taco-jpg/p196-algorithm',
 'prefix':PREFIX,'parent_commit':'9856103a72eda92b0d71a9c72c93ad390d2cc312','base_tree':'9deac812b7528aae2ff8524ccd20df52d44891a1',
 'files':rows,'unique_blobs':list(unique.values()),'owned_tree':owned,'expected_root_tree':base_root['sha'],
 'tree_elements':[{'path':PREFIX+'/'+r['path'],'mode':'100644','type':'blob','sha':r['git_blob']} for r in rows],
 'computed_owned_trees':computed,'computed_base_trees':{'reviews':base_reviews,'lane':base_lane,'reproduction':base_rep,'root':base_root},
 'counts':{'paths':len(rows),'unique_blobs':len(unique),'new_blobs':sum(r['decision']=='CREATE_EXACT_NEW_BLOB_ONCE' for r in unique.values()),
 'new_raw_bytes':sum(r['bytes'] for r in unique.values() if r['decision']=='CREATE_EXACT_NEW_BLOB_ONCE')},
 'all_parent_entries_retained':True,'ref_mutations':0,'source_only':True,'execution_authorized':False,'actual_compile_receipt':None,'actual_object':None,'P196':'UNRESOLVED'}
jfile(OUT/'publication_plan.json',plan)
# Bounded transfer fragments are transport-only copies, not independent source records.
payloads=[]
for row in unique.values():
 if row['decision']!='CREATE_EXACT_NEW_BLOB_ONCE':continue
 b=Path(row['local_path']).read_bytes()
 payloads.append({'git_blob':row['git_blob'],'sha256':row['sha256'],'bytes':row['bytes'],'encoding':'base64','content':base64.b64encode(b).decode()})
serialized=json.dumps(payloads,separators=(',',':'))
parts=OUT/'transport_parts';parts.mkdir()
for number,start in enumerate(range(0,len(serialized),90000)):
 (parts/f'part_{number:04d}.txt').write_text(serialized[start:start+90000])
print(json.dumps({'publication_plan':str(OUT/'publication_plan.json'),'plan_pin':pin((OUT/'publication_plan.json').read_bytes()),'counts':plan['counts'],
 'owned_tree':owned,'expected_root_tree':base_root['sha'],'transfer_parts':len(list(parts.iterdir())),'serialized_characters':len(serialized)},indent=2))
