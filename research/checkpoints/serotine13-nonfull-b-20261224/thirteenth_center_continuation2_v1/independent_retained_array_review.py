from pathlib import Path
from datetime import datetime,timezone
import ast,gc,gzip,hashlib,json,time
R=Path('/workspace/scratch/4b38b451f007');D=R/'p196_thirteenth_center_continuation2';O=R/'p196_thirteenth_center_continuation';N=D/'result';P=O/'result'
sha=lambda b:hashlib.sha256(b).hexdigest()
def rec(p):
 b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
def read(p):return json.loads(gzip.decompress(p.read_bytes()))
def array(name,old_n,new_n,extract=None):
 op=P/(name+'.json.gz');np=N/(name+'.json.gz');ob=gzip.decompress(op.read_bytes());nb=gzip.decompress(np.read_bytes())
 assert ob.startswith(b'[') and ob.endswith(b']\n'),name
 assert nb[:len(ob)-2]==ob[:-2],('serialized prefix changed',name)
 assert nb[len(ob)-2:len(ob)-1] in [b',',b']']
 old=json.loads(ob);assert len(old)==old_n;del old,ob;gc.collect()
 new=json.loads(nb);assert len(new)==new_n;extra=extract(new) if extract else None
 result={'array':name,'old_count':old_n,'new_count':new_n,'retained_serialized_prefix_byte_identical':True,'old_file':rec(op),'new_file':rec(np)}
 del new,nb;gc.collect();return result,extra
started=time.monotonic();manifest=json.loads((O/'SNAPSHOT_MANIFEST.json').read_text());assert manifest['archive_sha256']=='ae4a5097b8a9ac901245ba2a3edeaa2631362b0c6a49460cbe66da12a3311228'
for row in manifest['files']:assert rec(O/row['path'])['sha256']==row['sha256'],row['path']
report=json.loads((N/'report.json').read_text());assert report['status']=='QUALIFYING_ORIGINAL_CONTROL_FOUND' and report['actual196_membership_claimed'] is False
assert report['script_sha256']=='5a3e5dac240056ff0f346b4536160dad96d16ba1cb0aac626382cbcf4d740b2d'
assert rec(D/'continue_thirteenth.py')['sha256']==report['script_sha256']
oldsrc=(O/'continue_thirteenth.py').read_text();newsrc=(D/'continue_thirteenth.py').read_text()
def fns(s):return {n.name:ast.dump(n,include_attributes=False) for n in ast.walk(ast.parse(s)) if isinstance(n,ast.FunctionDef)}
of,nf=fns(oldsrc),fns(newsrc);unchanged=[]
for n in of:
 if n not in ['main','write_gz']:assert of[n]==nf[n],n;unchanged.append(n)
assert report['limits']=={'total_physical_states':500000,'total_augmented_states':2000000,'wall_seconds':35}
assert read(P/'physical_interrupted.json.gz')=={'node':86045,'next_child_index':35}
children=read(P/'pending_physical_children.json.gz');assert len(children)==40
assert read(P/'new_twelve_component_cache.json.gz')==[]
old_completed=set(read(P/'completed.json.gz'));assert len(old_completed)==86045
reviews=[]
def take_edges(xs):
 assert all(e['from'] not in old_completed for e in xs[235171:])
 counts=[0]*169933
 for e in xs:counts[e['from']]+=1
 return (xs[235171:235176],[e for e in xs[:235171] if e['from']==86045],counts)
x,(new_first,old_partial,adjcounts)=array('edges',235171,266304,take_edges);reviews.append(x)
assert len(old_partial)==35
ids=[e['to'] for e in old_partial+new_first]
x,node_data=array('nodes',150000,169933,lambda xs:{i:xs[i] for i in ids});reviews.append(x)
for e,(target,a,y) in zip(old_partial+new_first,children):
 assert e['from']==86045 and e['input']==a and e['output']==y and node_data[e['to']]==target
for name,oc,nc in [('depths',150000,169933),('parents',150000,169933),('closing_digits',150000,169933),('closure_complete',150000,169933),('augmented_parents',541907,629801),('augmented_transitions',749758,873686)]:
 x,_=array(name,oc,nc);reviews.append(x)
x,node_ids=array('augmented_states',541907,629801,lambda xs:[s[0] for s in xs]);reviews.append(x)
oldcur=read(P/'augmented_cursors.json.gz');cur=read(N/'augmented_cursors.json.gz')
assert len(oldcur)==541907 and len(cur)==629801
assert all(a<=b for a,b in zip(oldcur,cur))
assert all(0<=c<=adjcounts[node_ids[i]] for i,c in enumerate(cur))
assert sum(cur)==873686
completed=set(read(N/'completed.json.gz'));queue=read(N/'physical_frontier.json.gz')
assert len(completed)==117026 and old_completed<=completed
assert len(queue)==len(set(queue))==52907 and not completed.intersection(queue)
assert completed.union(queue)==set(range(169933))
assert read(N/'physical_interrupted.json.gz') is None and read(N/'pending_physical_children.json.gz') is None
assert read(N/'augmented_interrupted.json.gz')=={'augmented_state_id':391287,'next_adjacency_offset':8}
assert cur[391287]==8 and len(read(N/'augmented_frontier.json.gz'))==3
execution=json.loads((D/'execution.json').read_text());assert execution['exit_code']==0 and execution['proof_native_processes']==0
assert rec(D/'continuation.log')['sha256']==execution['stdout_sha256'] and rec(D/'continuation.stderr')['sha256']==execution['stderr_sha256']
binding=json.loads((D/'accepted_lean_spec_binding.json').read_text());E=R/'nonfull_b_thirteenth_canonical_run51687877016'
accept=json.loads((E/'accepted_tuples.json').read_text());am=next(r for r in accept['modules'] if r['module']=='P196Research13.BThirteenthCenterSearchSpec')
assert binding['original_artifact']==accept['artifact_pin'] and binding['accepted_module']==am
for local,kind in [('BThirteenthCenterSearchSpec.lean.txt','source'),('BThirteenthCenterSearchSpec.ImportedAudit.lean.txt','audit')]:
 b=(D/local).read_bytes();assert sha(b)==am[kind+'_sha256'] and len(b)==am[kind+'_bytes']
 assert b==(E/'evidence'/am[kind+'_file_in_artifact']).read_bytes()
w=(N/'witness.json').read_bytes();assert sha(w)=='51580bfe47d2d505e0548c712d2926ac7f2ed808e7a075e8d9524f7dc2c0292e'
result={'schema':'p196-r13-independent-retained-continuation-array-review-v1','reviewed_at_utc':datetime.now(timezone.utc).isoformat(),'reviewer':'/root/frontier_audit','status':'RETAINED_ARRAYS_SOURCE_DIFF_AND_ORIGINAL_SPEC_BINDING_PASSED_NUMERICAL_CONTROL_PENDING_LEAN','seconds':time.monotonic()-started,
 'input_checkpoint':'b05cdeee00774966774fa57450614d22b3be3a13','input_archive_sha256':manifest['archive_sha256'],'input_manifest':rec(O/'SNAPSHOT_MANIFEST.json'),'old_manifest_file_hashes_checked':len(manifest['files']),
 'new_script':rec(D/'continue_thirteenth.py'),'unchanged_function_asts':unchanged,'arrays':reviews,
 'saved_partial_expansion':{'node':86045,'children':40,'old_saved_prefix':35,'remaining_children_matched_to_first_five_appended_edges':5},
 'cursor_and_frontier_checks':{'old_augmented_cursors_monotone':True,'new_cursors_bounded_by_saved_adjacency':True,'cursor_sum_equals873686_saved_transitions':True,'physical_completed_and_queued_partition_all169933_states':True,'old_completed_states_have_no_new_edges':True,'exact_interrupted_augmented_cursor_and_three_queued_updates_preserved':True},
 'original_execution':execution,'accepted_search_spec_binding':rec(D/'accepted_lean_spec_binding.json'),'accepted_search_spec_source_sha256':am['source_sha256'],'accepted_search_spec_object_sha256':am['object_sha256'],'witness':rec(N/'witness.json'),'saved_core_cycle_review':rec(D/'saved_core_cycle_review.json'),
 'scope':'Data identity and continuation semantics only. Numerical orbit values and centre/transition generation were not reevaluated. The finite ordinary control still needs its own Lean proof; the graph remains open and actual196 membership is not claimed.',
 'physical_transition_generations':0,'inverse_queries':0,'numeric_orbit_evaluations':0,'proof_native_processes':0,'refs_changed':0}
p=D/'independent_retained_array_review.json';p.write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({'status':result['status'],'seconds':result['seconds'],'review':rec(p),'arrays':len(reviews)},indent=2))
