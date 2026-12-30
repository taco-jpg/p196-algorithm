from pathlib import Path
import hashlib,json,re
R=Path('/workspace/scratch/494839441414');P=R/'semantic_third79_certificate_preparation';A=P/'generated_late_delta_attempt01';O=R/'root_selected220_review'
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)})
 if not v:raise AssertionError(n)
idx=json.loads((A/'SOURCE_INDEX.json').read_text());dd=json.loads((A/'DECLARATIONS.json').read_text())['records'];apis=json.loads((A/'CALLED_API.json').read_text())['records'];parts=json.loads((A/'PARTITIONS.json').read_text())
raw=(P/'late_delta_selection/RESULT.json').read_bytes();data=json.loads(raw)
ck('saved_input',pin(raw)['git_blob']=='c4e8eae2dc74ce73e13fe28b4125b9f800bf3eec')
levels={r['phase']:r for r in data['levels']};sources={};newmods={r['module'] for r in idx['sources']}
for r in idx['sources']:
 b=(A/r['path']).read_bytes();t=b.decode();sources[r['module']]=t
 ck(r['module']+':pin',pin(b)=={k:r[k] for k in ['git_blob','bytes','sha256']})
 ck(r['module']+':imports',re.findall(r'^import (.+)$',t,re.M)==r['imports'])
 ck(r['module']+':topological',all(m not in newmods or m in sources for m in r['imports']))
 ck(r['module']+':prints',re.findall(r'^#print axioms (.+)$',t,re.M)==[x.split('.')[-1] for x in r['axiom_commands']])
 ck(r['module']+':no_escape',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',t))
 ck(r['module']+':all_declarations',re.findall(r'^(?:def|theorem) (\w+)',t,re.M)==[d['name'] for d in dd if d['module']==r['module']])
for d in dd:
 b=sources[d['module']].encode();n=d['qualified_name']
 ck(n+':full_range',b[d['start_byte']:d['end_byte']]==d['full'].encode());ck(n+':source',pin(b)==d['source'])
 for k in ['full','type','body']:ck(n+':'+k,pin(d[k])==d[k+'_pin'])
 pre=d['full'][:-len(d['body'])];sep=d['delimiter'].rstrip()
 ck(n+':decomposition',d['full'].endswith(d['body']) and pre.rstrip().endswith(sep) and pre.rstrip()[:-len(sep)].strip()==d['type'].strip())
lookup={d['name']:d for d in dd}
roots=[A,P/'forest_consumer_corrected',P/'forest_consumer',P,R/'frontier_terminal65_negative_certificate']
for a in apis:
 candidates=[Path(a['source_file'])]+[p/a['source_file'] for p in roots]+list((P/'forest_consumer'/'called_sources').rglob(Path(a['source_file']).name));found=None
 for p in candidates:
  if p.is_file() and pin(p.read_bytes())==a['source']:found=p;break
 ck('called:'+a['name']+':source',found is not None)
 t=found.read_text();ck('called:'+a['name']+':full',a['full'] in t)
 for k in ['full','type','body']:ck('called:'+a['name']+':'+k,pin(a[k])==a[k+'_pin'])
def right(xs):return xs[0] if len(xs)==1 else xs[0]+' ++ ('+right(xs[1:])+')'
def combine(s,names,proofs):
 if len(names)==1:return proofs[0]
 return f'append_sources {s} {names[0]} ({right(names[1:])}) joined{s+1} (targetGuard {s+1})\n    ({proofs[0]}) ({combine(s,names[1:],proofs[1:])})'
for s in range(53,66):
 body=lookup[f'deltaTree{s}']['body'];rows=[json.loads(z) for z in re.findall(r'\[(?:\d+,)*\d+\]',body)]
 ck(f'tree{s}:all_saved_rows',rows==levels[s]['rows'])
 ck(f'tree{s}:nodes',body.count('.node')==len(rows) and body.count('.empty')==len(rows)+1)
 ck(f'tree{s}:depth',all(len(q)==levels[s]['depth'] for q in rows))
 ck(f'tree{s}:join',lookup[f'joined{s}']['body'].strip()==f'.join (.leaf Terminal53PersistentThreeColumnLateCut.tree{s}) (.leaf deltaTree{s})')
for p in parts['parts']:
 s,n=p['phase'],p['part'];pn=f'partRows{s}_{n:03}';tn=f'partStep{s}_{n:03}'
 ck(pn+':literal',json.loads(lookup[pn]['body'])==levels[s]['rows'][32*n:32*n+32]==p['source_rows'])
 ck(tn+':complete_claim',lookup[tn]['type'].split(':',1)[1].strip()==f'forestStepClaim {s} {pn} joined{s+1} (targetGuard {s+1})')
 ck(tn+':kernel_body',lookup[tn]['body'].strip()=='unfold forestStepClaim\n  decide +kernel')
for g in parts['groups']:
 s=g['phase'];names=[f'partRows{s}_{n:03}' for n in g['parts']];proofs=[f'partStep{s}_{n:03}' for n in g['parts']]
 ck(g['rows_name']+':association',lookup[g['rows_name']]['body'].strip()==right(names))
 ck(g['step_name']+':full_assembly',lookup[g['step_name']]['body'].strip()=='exact '+combine(s,names,proofs))
for s in range(53,65):
 gs=[g for g in parts['groups'] if g['phase']==s];b=lookup[f'deltaStep{s}']['body'].strip()
 expected=f'rewrite [partition{s}]\n  exact '+combine(s,[g['rows_name'] for g in gs],[g['step_name'] for g in gs]) if gs else 'intro c\n  rfl'
 ck(f'deltaStep{s}:full_assembly',b==expected)
 b=lookup[f'step{s}']['body']
 ck(f'step{s}:reuse',all(x in b for x in [f'Terminal53PersistentThreeColumnLateCut.step{s}','from_tree_step','forest_step_strengthen_guard','extend_right','append_sources']) and 'decide' not in b)
 expected=f'''have oldTreeStep := from_tree_step {s} Terminal53PersistentThreeColumnLateCut.at{s} Terminal53PersistentThreeColumnLateCut.tree{s+1}
    (Terminal53PersistentThreeColumnLateCut.headGuard {s+1}) Terminal53PersistentThreeColumnLateCut.step{s}
  have oldGuardStep := Terminal53Stronger79.forest_step_strengthen_guard {s} Terminal53PersistentThreeColumnLateCut.at{s}
    (.leaf Terminal53PersistentThreeColumnLateCut.tree{s+1}) (Terminal53PersistentThreeColumnLateCut.headGuard {s+1})
    (targetGuard {s+1}) (targetGuard_implies_old_head {s+1}) oldTreeStep
  have oldExtended := extend_right {s} Terminal53PersistentThreeColumnLateCut.at{s} (.leaf Terminal53PersistentThreeColumnLateCut.tree{s+1})
    (.leaf deltaTree{s+1}) (targetGuard {s+1}) oldGuardStep
  exact append_sources {s} Terminal53PersistentThreeColumnLateCut.at{s} deltaAt{s} joined{s+1}
    (targetGuard {s+1}) oldExtended deltaStep{s}'''
 ck(f'step{s}:entire_body',b.strip()==expected)
ck('selected220:literal',json.loads(lookup['selected53']['body'])==levels[53]['rows'] and len(levels[53]['rows'])==220)
ck('empty65:literal',not levels[65]['rows'] and lookup['empty65']['body'].strip()=='rfl')
ck('counts',len(idx['sources'])==53 and len(dd)==470 and len(parts['parts'])==170 and len(parts['groups'])==24 and sum(len(x['rows']) for x in levels.values())==5313)
ck('prints234',sum(len(x['axiom_commands']) for x in idx['sources'])==234)
report={'schema':'p196-selected220-independent-static-review-v1','status':'PASS_SOURCE_DATA_API_ONLY','checks':checks,'count':len(checks),'source_count':53,'declarations':470,'called':len(apis),'data_pin':pin(raw),'source_index':pin((A/'SOURCE_INDEX.json').read_bytes()),'Lean_invocations':0,'query_calls':0,'finite_predicate_replays':0}
p=O/'COMPARISON.json';p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'checks':len(checks),'pin':pin(p.read_bytes())}))
