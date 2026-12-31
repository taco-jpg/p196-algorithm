"""Literal old125 authority plus two original accepted suppliers; no native work."""
from pathlib import Path,PurePosixPath
import json,types
from parent_acceptance import verify_parent,normal,EXPECTED
HROOT='/workspace/library-files/p196-research-scratch-5c8c105226cc/root108-twelve-four-two-native-v1'
N621='P196.Direct196Overflow.BSixTwoOneObstruction'
NEW=tuple(EXPECTED)
def verify_provider_authority(C,P,W,R,L,K,exact,need,sha,pin):
 W=Path(W);a=C['provider_authority'];saved={}
 def read(x):
  rel=PurePosixPath(x['relative_path']);need(not rel.is_absolute() and '..' not in rel.parts,'owned metadata path')
  p=W/rel;need(p.is_file() and not p.is_symlink(),'owned immutable metadata '+str(rel));b=p.read_bytes();exact(b,x);saved[p]=b;return b
 H=Path(a['inherited125_root']);need(str(H)==HROOT and H.is_dir() and not H.is_symlink(),'exact immutable125 metadata root')
 prior={}
 for key,x in a['inherited125_files'].items():
  p=H/x['relative_path'];need(p.is_file() and not p.is_symlink(),'immutable125 file '+key);prior[key]=p.read_bytes();exact(prior[key],x)
 need(a['inherited125_files']['config']['git_blob']=='e131deed1593d6f617778c5daa368990529e75bc' and a['inherited125_files']['providers']['git_blob']=='6c89526c00240f1efa5e85e07c0070f412b6eda0','frozen125 anchors')
 hc=json.loads(prior['config']);hp=json.loads(prior['providers']);hm=json.loads(prior['manifest']);ref=json.loads(read(a['inherited125_reference']))
 need(ref['root']==str(H) and ref['selected1242_target_is_not_a_provider'] and ref['no_target_acceptance_claimed'],'1242 is metadata reference only')
 need(ref['files']==hm['files']+[dict(relative_path='controls/manifest.json',**normal(a['inherited125_files']['manifest']))],'complete inherited125 frozen manifest')
 for x in ref['files']:
  p=H/x['relative_path'];need(p.is_file() and not p.is_symlink(),'inherited frozen metadata exists');exact(p.read_bytes(),x)
 need(len(hp['providers'])==125 and set(P['providers'])==set(hp['providers'])|set(NEW) and len(P['providers'])==127,'exact125 plus two accepted suppliers')
 for n,row in hp['providers'].items():need(P['providers'][n]==row,'literal inherited provider row '+n)
 need(P['topological_order']==hp['topological_order']+list(NEW),'exact127 provider order')
 for key in ('runtime','limits','allowed_axioms','historical_boundaries','runtime_paths'):need(C[key]==hc[key],'unchanged runtime/resources/qualifications '+key)
 need(C['inherited_retained_acceptances']==hc['retained_acceptances'] and {n:x for n,x in C['retained_acceptances'].items() if n not in NEW}==hc['retained_acceptances'],'complete inherited acceptance descriptors literal')
 need(C['accepted_proof_replays']==0 and a['new_scoped_native_provider_count']==2,'two original suppliers only, no accepted replay')
 inherited=types.ModuleType('p196_six_literal125_authority');inherited.__file__=str(H/a['inherited125_files']['helper']['relative_path'])
 exec(compile(prior['helper'],inherited.__file__,'exec'),inherited.__dict__)
 inherited.verify_provider_authority(hc,hp,H,R,L,K,exact,need,sha,pin)
 oldp=json.loads((Path(hc['provider_authority']['immutable_old124_context']['root'])/'input/providers.json').read_bytes())
 utility=(W/'controls/reference_gate_utility.py').read_bytes();exact(utility,C['utility'])
 u=types.ModuleType('p196_six_axiom_parser_only');u.__file__=str(W/'controls/reference_gate_utility.py');exec(compile(utility,u.__file__,'exec'),u.__dict__)
 for n in NEW:verify_parent(n,C,P,hc,oldp,L,K,read,exact,need,u)
 joins=json.loads(read(a['additive_parent_joins']));need(joins['frozen_source_plans_rewritten'] is False and joins['accepted_dependency_replays']==0,'frozen plans preserved by additive joins')
 keyed={(x['source_plan'],x['module']):x for x in joins['rows']};need(len(keyed)==len(joins['rows'])==553,'all source-plan joins unique')
 targets={t['module']:t for t in C['targets']};seen=set()
 for t in C['targets']:
  short=t['short'];plan=json.loads((W/t['source_plan_path']).read_bytes());accepted=plan.get('accepted_providers',plan.get('providers'));pending=dict(plan.get('pending_providers',{}))
  for n,oldrow in accepted.items():
   if oldrow.get('object') is None:pending[n]=oldrow;continue
   key=(short,n);seen.add(key);j=keyed[key];row=P['providers'][n]
   need(j['original_row']==oldrow and j['selected_row']==row and j['kind']=='ACCEPTED_SAME_SOURCE_OBJECT_IMPORTS','whole original accepted row joined')
   need(j['whole_row_equal']==(oldrow==row),'whole-row equality qualification accurate')
   need(normal(oldrow['source'])==normal(row['source']) and normal(oldrow['object'])==normal(row['object']) and oldrow['imports']==row['imports'],'exact source/object/import identity')
  for n,oldrow in pending.items():
   key=(short,n);seen.add(key);j=keyed[key];need(j['original_row']==oldrow,'frozen pending row remains literal')
   if n in targets:
    selected=targets[n];need(short=='early1213' and selected['short']=='late1213' and j['kind']=='NEW_PRIOR_TARGET_REQUIRES_ACTUAL_FOUR_GATE_ACCEPTANCE' and j['selected_target']==selected,'only the late-to-early within-batch dependency')
    need(normal(oldrow['source'])==normal(selected['source']) and normal(oldrow['audit'])==normal(selected['audit']) and oldrow['imports']==selected['imports'],'exact pending late source/audit/imports');continue
   row=P['providers'][n];need(j['selected_row']==row and normal(oldrow['audit'])==normal(row['original_acceptance_record']['audit']) and oldrow['imports']==row['imports'],'pending-to-actual audit/import identity')
   if normal(oldrow['source'])==normal(row['source']):need(j['kind']=='PENDING_FROZEN_SOURCE_JOIN_TO_ACTUAL_ACCEPTANCE' and j['compatibility'] is None,'literal pending source now accepted')
   else:
    need(short=='6263' and n==N621 and oldrow['source']['git_blob']=='c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d' and row['source']['git_blob']=='8f6a0ea611aa8f4640d0ba7a6fb641520bc100db','only measured +99 proof normalization')
    need(j['kind']=='PENDING_SOURCE_PLUS99_PROOF_NORMALIZATION_JOIN_TO_ACTUAL621' and j['compatibility']==dict(inherited125_root=str(H),delta_map='43dc5104d4c4cff41bcf39941944346f41dd04f7',delta_report='a78bff0726a9c9aa90d51f063a7d55a4ac63cd10',source_delta_bytes=99,public_types_and_full4_audit_unchanged=True),'explicit inherited whole inverse/peer compatibility')
 need(seen==set(keyed),'no omitted or surplus plan join')
 for key,x in a['inherited125_files'].items():need((H/x['relative_path']).read_bytes()==prior[key],'immutable inherited125 input unchanged')
 for p,b in saved.items():need(p.read_bytes()==b,'owned authority input unchanged '+str(p.relative_to(W)))
 return dict(status='EXACT127_AUTHORITY_PASS',literal_inherited_rows=125,additional_original_suppliers=2,original_added_passed_actions=8,source_plan_joins=553,accepted_dependency_replays=0,native_actions=0)
