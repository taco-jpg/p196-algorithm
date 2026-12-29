"""Reuse the literal old124 authority as metadata; no621 target is imported or accepted here."""
from pathlib import Path
import importlib.util,json
def normal(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 a=C['provider_authority'];s=a['immutable_621_context'];O=Path(s['root'])
 need(str(O)=='/workspace/library-files/p196-research-scratch-5c8c105226cc/root105-six-two-one-native-v1' and not O.is_symlink(),'exact immutable metadata reference root')
 data={}
 for name,x in s['files'].items():
  q=O/x['relative_path'];need(q.is_file() and not q.is_symlink(),'original metadata real file '+name);b=q.read_bytes();exact(b,x);data[name]=b
 oldC=json.loads(data['config']);oldP=json.loads(data['providers']);oldplan=json.loads(data['source_plan'])
 need(P==oldP and len(P['providers'])==124,'entire original124 provider ledger literal')
 for k in ['limits','runtime','allowed_axioms','historical_boundaries','retained_acceptances']:need(C[k]==oldC[k],'unchanged historical/runtime qualification '+k)
 spec=importlib.util.spec_from_file_location('p196_pair_literal_621_provider_authority',O/s['files']['helper']['relative_path']);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 m.verify_provider_authority(oldC,oldP,O,R,L,K,exact,need,sha,pin)
 for name,x in s['files'].items():need((O/x['relative_path']).read_bytes()==data[name],'original metadata unchanged '+name)
 need(len(C['targets'])==len(a['selected_plans'])==2,'two reviewed normalization targets only')
 for index,(t,x) in enumerate(zip(C['targets'],a['selected_plans'])):
  raw=(W/x['relative_path']).read_bytes();exact(raw,x);selected=json.loads(raw)
  need(selected['providers']==P['providers']==oldplan['providers'],'all124 whole provider records literal')
  need(selected['accepted_provider_count']==124 and selected['pending_provider_count']==0 and selected['node_count']==125,'independent accepted124 closure')
  need(selected['target']['module']==C['fixed_order'][index]==t['module'],'exact ordered target')
  for k in ['source','audit']:need(normal(t[k])==normal(selected['target'][k]),'selected target '+k)
  need(selected['target']['imports']==t['imports']==EXPECTED_IMPORTS[t['module']],'exact accepted imports')
  need(selected['topological_order'][:-1]==P['topological_order'] and selected['topological_order'][-1]==t['module'],'minimal provider order')
  for n in C['fixed_order']:
   if n!=t['module']:need(n not in selected['graph'],'independent target is not a supplier')
  need('P196.Direct196Overflow.BSixTwoOneObstruction' not in selected['graph'],'no pending621 import')
 need(C['accepted_proof_replays']==0 and a['old621_target_acceptance_imputed'] is False,'no new accepted-provider proof action')

EXPECTED_IMPORTS={'P196.Direct196Overflow.BSixEightSevenFourthBound': ['Lean', 'P196.Direct196Overflow.BTenEighteenZeroNineReturn', 'P196.Actual196BSecondNongrowingRootOneGrowingRestriction'], 'P196.Direct196Overflow.BTwoEightNineFourthBound': ['Lean', 'P196.Direct196Overflow.BTenEighteenZeroNineReturn'], 'P196.Direct196Overflow.BOneFiveTenFourthLowerBound': ['Lean', 'P196.Direct196Overflow.BTenEighteenZeroNineReturn']}
