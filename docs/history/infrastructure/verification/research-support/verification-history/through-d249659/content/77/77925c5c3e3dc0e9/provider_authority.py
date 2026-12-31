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
 spec=importlib.util.spec_from_file_location('p196_59514_literal_621_provider_authority',O/s['files']['helper']['relative_path']);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
 m.verify_provider_authority(oldC,oldP,O,R,L,K,exact,need,sha,pin)
 for name,x in s['files'].items():need((O/x['relative_path']).read_bytes()==data[name],'original metadata unchanged '+name)
 selected=json.loads((W/'input/source_plan.selected.json').read_bytes());exact((W/'input/source_plan.selected.json').read_bytes(),a['selected_plan'])
 need(selected['providers']==P['providers']==oldplan['providers'],'all124 entire provider records literal')
 need(selected['accepted_provider_count']==124 and selected['pending_provider_count']==0 and selected['node_count']==125,'independent accepted124 target closure')
 need(selected['target']['module']=='P196.Direct196Overflow.BFiveNineFiveFourteenReturn','one59514 target')
 for k in ['source','audit']:need(normal(C['targets'][0][k])==normal(selected['target'][k]),'target '+k+' exact')
 need(selected['target']['imports']==C['targets'][0]['imports']==['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn'],'unchanged exact direct accepted imports')
 need(selected['topological_order'][:-1]==P['topological_order'] and selected['topological_order'][-1]==selected['target']['module'],'minimal ordered124 provider set')
 for n in ['P196.Direct196Overflow.BSixTwoOneObstruction','P196.Direct196Overflow.BThreeThreeFiveObstruction','P196.Direct196Overflow.BThreeThreeEightObstruction']:need(n not in selected['graph'],'no pending obstruction target imported '+n)
 need(C['accepted_proof_replays']==0 and C['provider_authority']['old621_target_acceptance_imputed'] is False,'no621 acceptance or supplier replay imputed')
