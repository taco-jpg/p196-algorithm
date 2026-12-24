"""Read the ended sparse attempt with the unchanged verifier. No new search."""
from pathlib import Path
if not __debug__: raise RuntimeError("Recovery requires Python assertions; -O is forbidden")
import copy, hashlib, json, sys
ROOT=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(ROOT),str(ROOT/'dfa196_search')]
from warm_ice_records_sparse import validate_config,audit_history,read_candidate
from sparse_dataset_journal import read_dataset_bytes,apply_refinement
from resume_protocol import variable_top
from native_artifact_recovery.derive_continuation import arithmetic,word
def enc(v):return json.dumps(v,sort_keys=True,separators=(',',':')).encode()
def sha(b):return hashlib.sha256(b).hexdigest()
def put(p,v):
 b=enc(v)+b'\n';assert not p.exists() or p.read_bytes()==b,str(p)
 if not p.exists():p.write_bytes(b)
 return dict(path=str(p.relative_to(ROOT)),bytes=len(b),sha256=sha(b))

EXPECTED_SOURCES = {
 'dfa196_search/warm_ice_records_sparse.py': '96dc25f9077d97a2a92e77316a1652d51ae4101996e6f04c587533cb74957396',
 'dfa196_search/sparse_dataset_journal.py': '85e86327148f71b1e45721b4bdad244d9d2573bfe48360fab677d7ddeb53fe2c',
 'dfa196_search/resume_protocol.py': 'f72945e8cd298b0e383ac71e4f06df1b42f09ea0c167e39d4db1c503f368baa6',
 'defect_research/prior_f3d4/PRO-R07-b-f3d4/checker-work/folded_dfa.py': '586fe21bd503e4e2a31340a3f9c3cae456744c7f8e84cc8c12a27182395b0c89',
}
def check_source_pins():
 for name,pin in EXPECTED_SOURCES.items():
  assert sha((ROOT/name).read_bytes())==pin,name
 assert not any(n.startswith(('pysat','pysolvers','z3')) for n in sys.modules)
def prefix_view_audit(rd,cfg):
 assert sorted(p.name for p in (rd/'query_commits').glob('*.json'))==[f'{i:06d}.json' for i in range(1870)]
 assert sorted(p.name for p in (rd/'queries').glob('*.json.gz'))==[f'{i:06d}.json.gz' for i in range(1871)]
 assert sorted(p.name for p in (rd/'refinements').glob('*.json'))==[f'{i:06d}.json' for i in range(1870)]
 view=ROOT/'native_continuation_actions21/complete_prefix_view'
 assert not view.exists()
 view.mkdir()
 excluded=[]
 for item in sorted(rd.iterdir()):
  target=view/item.name
  if item.name in ('queries','refinements'):
   target.mkdir()
   omitted='001870.json.gz' if item.name=='queries' else '001869.json'
   assert (item/omitted).is_file()
   for child in sorted(item.iterdir()):
    assert child.is_file() and not child.is_symlink()
    if child.name==omitted:
     excluded.append(dict(path=str(child.relative_to(rd)),bytes=child.stat().st_size,sha256=sha(child.read_bytes())))
    else: (target/child.name).symlink_to(child.resolve())
   target.chmod(0o555)
  else: target.symlink_to(item.resolve(),target_is_directory=item.is_dir())
 view.chmod(0o555)
 assert {r['path'] for r in excluded}=={'queries/001870.json.gz','refinements/001869.json'}
 result=audit_history(view,cfg)
 assert result['iteration']==1869
 result.update(extra_complete_refinement=True,committed_queries_checked=1870,
  completed_journals_present=1870,view_excluded=excluded,unchanged_audit_history=True)
 return result
def model_accepts(model,w):
 body,center=word(w);q=0
 for a in body:q=model['delta'][q][a]
 return model['accept'][q][0 if center is None else center+1]
def checked_final_journal(rd,cfg,history,d):
 i=history['iteration'];assert i==1869
 p=rd/'refinements'/f'{i:06d}.json';raw=p.read_bytes();j=json.loads(raw)
 assert raw==enc(j)+b'\n'
 candidate,candidate_raw=read_candidate(rd,cfg,i,history['query_sha256'])
 assert j['iteration']==i and j['query_sha256']==history['query_sha256']
 assert j['config_sha256']==sha(enc(cfg))
 assert j['candidate_sha256']==sha(candidate_raw) and j['model_sha256']==candidate['model_sha256']
 vp=rd/'validation'/f'{i:06d}.json';vr=vp.read_bytes();v=json.loads(vr)
 assert vr==enc(v)+b'\n'
 for k,value in dict(iteration=i,config_sha256=sha(enc(cfg)),query_sha256=history['query_sha256'],candidate_sha256=sha(candidate_raw)).items():
  assert v.get(k)==value,k
 assert v['safety_complete'] is True and v['safety_witness'] is None
 assert v['closure_complete'] is True and v['closure_witness'] is not None
 assert v['independent_check_complete'] is False
 assert j['safety_witness']==v['safety_witness'] and j['closure_witness']==v['closure_witness']
 assert j['safety_stats']==v['safety_stats'] and j['closure_stats']==v['closure_stats']
 assert j['negative'] is None and j['native_search_state_saved'] is False
 edge=v['closure_witness']
 assert j['implication']==[edge['source'],edge['target']]
 model=candidate['model']
 assert model_accepts(model,edge['source']) and not model_accepts(model,edge['target'])
 assert all(model_accepts(model,w) for w in d['positives'])
 assert all(not model_accepts(model,w) for w in d['negatives'])
 assert all(not model_accepts(model,u) or model_accepts(model,w) for u,w in d['implications'])
 history['last_complete_journal_validation']=dict(iteration=i,journal_sha256=sha(raw),
  candidate_sha256=sha(candidate_raw),model_sha256=candidate['model_sha256'],
  validation_sha256=sha(vr),candidate_labels_checked=True,recorded_physical_counterexample_checked=True)
 return j
def inspect_uncommitted_query(rd,fragment):
 import gzip,zlib
 p=rd/'queries/001870.json.gz';raw=p.read_bytes()
 result=dict(path=str(p.relative_to(rd)),bytes=len(raw),sha256=sha(raw),used_to_establish_cursor=False)
 try:decoded=gzip.decompress(raw)
 except (EOFError,OSError,zlib.error) as error:
  result.update(status='INCOMPLETE_GZIP_PRESERVED',decode_error=type(error).__name__)
 else:
  assert decoded==enc(fragment),'Complete uncommitted query differs from checked journal'
  result.update(status='COMPLETE_BYTES_WITHOUT_COMMIT',logical_query_sha256=sha(decoded))
 return result
def verify_payload_readback(pin,rd):
 inventory_path=ROOT/'native_continuation_actions21/payload_inventory.json'
 raw=inventory_path.read_bytes();assert sha(raw)==pin['payload_inventory_sha256']
 rows=json.loads(raw)
 assert sorted(r['path'] for r in rows)==sorted(str(p.relative_to(rd)) for p in rd.rglob('*') if p.is_file())
 for r in rows:
  p=rd/r['path'];assert p.stat().st_size==r['bytes'] and sha(p.read_bytes())==r['sha256']
def requested_membership(d,cache,inventory,rd,out):
 negatives={word(r['fold']):r for r in d['negative_chains']}
 probes=[]
 for p in sorted((rd/'bounded_probe_records').glob('*.json')):
  raw=p.read_bytes();r=json.loads(raw)
  probes.append((word(r['fold']),dict(record=r,path=str(p.relative_to(rd)),sha256=sha(raw))))
 lookup={word(r['fold']):r for r in cache['entries']}
 rows=[]
 for value in [[[2,15,3,2],2],[[10,6,14],2]]:
  w=word(value);rows.append(dict(fold=value,negative_chain=negatives.get(w),
   cached_record=lookup.get(w),completed_probe_records=[r for key,r in probes if key==w],
   lookup_only=True,new_trajectory_evaluations=0))
 return put(out/'requested_word_membership.json',rows)

def main():
 check_source_pins()
 pin=json.loads((ROOT/'native_continuation_actions21/native_artifact_readback.json').read_text())
 rd=Path(pin['run_dir']);out=ROOT/'native_continuation_actions21/recovered_cursor';out.mkdir(parents=True,exist_ok=True)
 cfg=json.loads((rd/'config.json').read_text());run=json.loads((rd/'run.json').read_text())
 assert run['phase']=='FINISHED' and sha(enc(cfg))==run['config_sha256']
 validate_config(cfg,json.loads((rd/'prefix_certificate.json').read_text())['prefixes'])
 assert cfg['states']==21 and cfg['retained_completed_refinements']==4935
 assert cfg['dataset_sha256']=='2e1c52854d1b51219c3d731efc3bc835ac20eecef5ef797794ba0848ef1b47c8'
 verify_payload_readback(pin,rd)
 print('Checking complete query/refinement history with bounded storage.',flush=True)
 history=prefix_view_audit(rd,cfg);print(json.dumps({'verified_history':history}),flush=True)
 raw=read_dataset_bytes(rd,history['iteration']);d=json.loads(raw)
 assert sha(raw)==json.loads((rd/'checkpoint.json').read_text())['dataset_sha256']
 if history['extra_complete_refinement']:
  j=checked_final_journal(rd,cfg,history,d)
  d,fragment=apply_refinement(d,j)
  assert variable_top(fragment['variables'],history['total_variables'])==fragment['total_variables']
  history['uncommitted_query']=inspect_uncommitted_query(rd,fragment)
  assert all(type(row)is list and all(type(v)is int and v!=0 and abs(v)<=d['variables'] for v in row) for row in fragment['clauses'])
  put(out/'completed_last_delta_next_fragment.json',fragment)
 initial_raw=(rd/'samples.json').read_bytes();initial=json.loads(initial_raw)
 assert sha(initial_raw)==cfg['dataset_sha256']
 assert set(map(word,d['positives']))==set(map(word,initial['positives']))
 oldneg={word(r['fold']):r['integers'] for r in initial['negative_chains']}
 neg={word(r['fold']):r['integers'] for r in d['negative_chains']}
 assert all(neg[w]==chain for w,chain in oldneg.items())
 oldedges={tuple(map(word,e)) for e in initial['implications']}
 edges={tuple(map(word,e)) for e in d['implications']};assert oldedges<=edges
 checked=arithmetic(d);checked['positive_provenance']='Exact unchanged31 positive words from reviewed Short19 input.'
 inherited=cfg['retained_completed_refinements'];count=d['cumulative_refinements']
 assert count==history['iteration']+int(history['extra_complete_refinement'])==len(d['iterations'])
 assert count==1870 and inherited+count==6805 and len(d['positives'])==31
 put(out/'exact_recovered_dataset.json',d);samples=copy.deepcopy(d)
 samples['continuation_provenance']=dict(original_run=pin['run'],inherited_completed_refinements=inherited,
  newly_completed_refinements=count,completed_refinements_preserved=inherited+count,
  final_logical_query_sha256=d['query_sha256'],parent_samples_sha256=sha(initial_raw),
  parent_provenance=initial.get('continuation_provenance'),native_search_state_reused=False,
  no_new_arithmetic_probes=True,final_snapshot_committed=not history['extra_complete_refinement'])
 sp=put(out/'continuation_samples.json',samples)
 put(out/'new_negative_chains.json',[dict(fold=w,integers=neg[w]) for w in sorted(set(neg)-set(oldneg),key=repr)])
 cache_raw=(rd/'initial_probe_cache.json').read_bytes();assert sha(cache_raw)==cfg['probe_cache_sha256']
 cache=json.loads(cache_raw);byword={word(r['fold']):r for r in cache['entries']};assert len(byword)==len(cache['entries'])
 seen=set();counts={'UNKNOWN':0,'FINITE_PALINDROME_HIT':0};unapplied=[];inventory=[]
 for p in sorted((rd/'bounded_probe_records').glob('*.json')):
  rb=p.read_bytes();r=json.loads(rb);w=word(r['fold'])
  assert w not in seen and r['config_sha256']==sha(enc(cfg)) and r['horizon']==120
  assert r['initial_cache_sha256']==sha(cache_raw) and r['all_time_conclusion'] is False
  assert p.name==sha(enc([w,120]))+'.json'
  assert sha((rd/'candidates'/f"{r['iteration']:06d}.json").read_bytes())==r['candidate_sha256']
  seen.add(w);counts[r['outcome']]+=1
  if r['outcome']=='FINITE_PALINDROME_HIT':
   arithmetic(dict(positives=[],negatives=[r['fold']],negative_chains=[dict(fold=r['fold'],integers=r['integers'])],implications=[]))
   if w in neg:assert neg[w]==r['integers']
   else:unapplied.append(dict(r,source_payload_sha256=sha(rb),unapplied=True))
  else:
   assert r['outcome']=='UNKNOWN' and r['integers'] is None and w not in byword
   byword[w]=dict(fold=r['fold'],outcome='UNKNOWN',horizon=120,source_run=pin['run'],
    source_payload_sha256=sha(rb),source_iteration=r['iteration'],source_candidate_sha256=r['candidate_sha256'],all_time_conclusion=False)
  inventory.append(dict(path=str(p.relative_to(rd)),sha256=sha(rb),outcome=r['outcome'],iteration=r['iteration']))
 cache['entries']=[byword[w] for w in sorted(byword,key=repr)]
 cache['recovery']=dict(original_run=pin['run'],parent_cache_sha256=sha(cache_raw),completed_records=len(seen),
  counts=counts,no_new_arithmetic_probes=True,unknown_adds_no_constraints=True,unapplied_finite_hits=len(unapplied))
 ca=put(out/'continuation_probe_cache.json',cache)
 put(out/'unapplied_completed_finite_hits.json',unapplied);put(out/'probe_inventory.json',inventory)
 lookup_receipt=requested_membership(d,cache,inventory,rd,out)
 verify_payload_readback(pin,rd);check_source_pins()
 report=dict(requested_word_lookup=lookup_receipt,source_pins=EXPECTED_SOURCES,schema='p196-sparse-ice-recovered-cursor-v1',status='PASS',run=pin['run'],history=history,
  outcome=run['outcome'],stop_reason=run.get('stop_reason'),artifact=pin,inherited_refinements=inherited,final_logical_query_sha256=d['query_sha256'],
  newly_completed_refinements=count,total_completed_refinements=inherited+count,
  new_negative_heads=len(neg)-len(oldneg),new_physical_implications=len(edges)-len(oldedges),arithmetic=checked,
  samples=sp,cache=ca,completed_probes=counts,cached_unknowns=len(byword),unapplied_finite_hits=len(unapplied),
  native_state_reused=False,lean_theorem=False,mathematical_status='P196_UNRESOLVED')
 put(out/'recovery_review.json',report);print(json.dumps(report,indent=2),flush=True)
if __name__=='__main__':main()
