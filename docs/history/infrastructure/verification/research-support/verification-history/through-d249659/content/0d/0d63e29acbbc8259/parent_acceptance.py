"""Verify two existing original four-gate receipts; performs no proof action."""
from pathlib import Path
import json
ACTIONS=('strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit')
EXPECTED={
'P196.Direct196Overflow.BOneTenElevenOneReturn':{'outcome':'fff5b0efe3b307a027a8adb8867c5a11ced803d3','registry':'e842768bfe1d45c21ce1c5dc6502936989aadadb','completion':'b31d1355ec6bc274224fd39ce91b92bb24259c10','source':'040ccadd66c2341e5af5aad599f56813406b9e3d','audit':'4bdecddd67ac918c1ccd59ef0fcfa8975a2e19df','evidence_map':'873b2bfd453c277c0a50c98b7d13944abf9b4eff','publication_receipt':'10fc9d4bc952335afe77532bb2150c46d3079995'},
'P196.Direct196Overflow.BFiveNineFiveFourteenReturn':{'outcome':'301f77bca1d7b8fbc2d1df8d835d704c0e78beec','registry':'407900549298d17cd8404eef63f3d9c7c5f19c20','completion':'a45822fd2f74993a1481ebe1aeae848c556c49e7','source':'7c836d1c875be18f00d0844ed4fd27ac00e727e3','audit':'7b7e0ee8f77c2948fd53351517b9116d32b746e9','evidence_map':'aa36bea3fdef4b26bf50f7059015356bfc931e21','publication_receipt':'0c3537d99cc28cf20bb375ccd0b019cbc13d319d'}}
def normal(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def verify_parent(n,C,P,hc,oldp,L,K,read,exact,need,u):
 d=C['retained_acceptances'][n];roles=d['roles'];data={key:read(x) for key,x in roles.items()}
 for x in d['files']:read(x)
 for key,git in EXPECTED[n].items():need(roles[key]['git_blob']==git,'original accepted identity '+n+' '+key)
 need(d['original_status']==d['qualification']=='ORIGINAL_SCOPED_FOUR_GATE_ACCEPTANCE' and d['accepted_dependency_replays']==d['new_mathematical_credit_for_reused_provider']==0,'original acceptance/no new credit')
 o=json.loads(data['outcome']);reg=json.loads(data['registry']);comp=json.loads(data['completion']);pc=json.loads(data['config']);pp=json.loads(data['providers']);pm=json.loads(data['manifest']);row=P['providers'][n];ar=row['original_acceptance_record']
 need(list(reg)==[n] and reg[n]==ar and o['module']==n and o['status']==comp['status']=='SCOPED_RESEARCH_ACCEPTANCE' and o['all_actions']==4,'completed original singleton')
 need(comp['targets']==[n] and tuple(comp[k] for k in ('full_theorem_assertions','definition_signatures','definition_body_assertions','axiom_endpoint_count','successful_proof_actions'))==(2,1,1,3,4),'original full2/predicate accounting')
 need(comp['accepted_dependency_compilations']==comp['accepted_dependency_replays']==0 and o['accepted_dependency_compilation'] is False and o['accepted_dependency_replay'] is False,'no original accepted-provider replay')
 need(o['earlier_target_acceptances']=={} and o['full_theorem_assertions']==2 and o['definition_signatures']==1 and o['axiom_endpoint_count']==3,'original single target scope')
 for key in ('source','object'):need(o[key]==ar[key]==row[key],'same accepted source/object tuple '+key)
 need(o['audit']==ar['audit'] and normal(roles['source'])==normal(o['source']) and normal(roles['audit'])==normal(o['audit']),'whole accepted source/audit bodies')
 need(row['authority']['kind']=='original_scoped_four_gate_acceptance' and row['authority']['outcome_blob']==roles['outcome']['git_blob'] and row['authority']['completion_blob']==roles['completion']['git_blob'],'actual provider authority')
 need(normal(row['authority']['registry'])==normal(roles['registry']) and row['authority']['evidence_map']==roles['evidence_map']['git_blob'] and row['authority']['publication_receipt']==roles['publication_receipt']['git_blob'],'actual complete physical custody')
 need(row['imports']==o['imports']==['Lean','P196.Direct196Overflow.BTenEighteenZeroNineReturn'],'actual accepted provider imports')
 need(pp==oldp and pc['runtime']==C['runtime'] and pc['limits']==C['limits'] and pc['allowed_axioms']==C['allowed_axioms'],'exact original124/runtime/limits')
 need(pc['historical_boundaries']==o['historical_qualifications']==C['historical_boundaries'] and pc['retained_acceptances']==o['retained_provider_acceptances']==hc['inherited_retained_acceptances'],'original historical and scoped qualifications')
 need(len(pc['targets'])==1 and pc['targets'][0]['module']==n,'original singleton contract')
 t=pc['targets'][0]
 for key in ('source','audit'):need(normal(t[key])==normal(o[key]),'original complete target contract '+key)
 for ok,rk in [('contract','config'),('control_manifest','manifest'),('runner','runner'),('runtime_readiness','runtime_readiness'),('input_closure','providers'),('restoration','restoration')]:need(normal(o[ok])==normal(roles[rk]),'original outcome binds '+rk)
 need(normal(comp['accepted_registry'])==normal(roles['registry']) and normal(comp['control_manifest'])==normal(roles['manifest']),'completion registry/manifest')
 fref=json.loads(read(d['original_frozen_reference']));frozen={x['relative_path']:x for x in pm['files']}
 need(fref['root']==d['original_context'] and fref['files']==pm['files'] and len(frozen)==len(pm['files'])==(40 if n.endswith('BOneTenElevenOneReturn') else 53),'complete original frozen input set')
 for x in fref['files']:
  p=Path(d['original_context'])/x['relative_path'];need(p.is_file() and not p.is_symlink(),'original immutable parent input');exact(p.read_bytes(),x)
 for key,rel in d['frozen_role_paths'].items():need(normal(frozen[rel])==normal(roles[key]),'exact frozen role '+key)
 eps=t['endpoints'];defs=t['definition_endpoints']
 need(eps==o['endpoints']==o['source_endpoints'] and t['theorem_endpoints']==o['theorem_endpoints'] and defs==o['definition_endpoints'] and len(eps)==3 and len(defs)==1,'complete original endpoint inventory')
 need(set(o['axioms'])==set(eps) and ar['axioms']==o['axioms'] and all(set(x)<=set(C['allowed_axioms']) for x in o['axioms'].values()) and o['axioms'][defs[0]]==[],'permitted original axioms/empty predicate')
 ram=Path(pc['ram_stage']);src=ram/'sources'/Path(*n.split('.')).with_suffix('.lean');obj=ram/'lib'/Path(*n.split('.')).with_suffix('.olean');attempt=Path(ar['outcome']).parent
 commands=[[str(L),'-j1','-DwarningAsError=true','-o',str(obj),str(src)],[str(K),n],[str(L),'-j1','-DwarningAsError=true',str(attempt/'ImportedAudit.lean')],[str(L),'-j1','-DwarningAsError=true',str(attempt/'selected_audit.lean')]]
 need([a['name'] for a in o['actions']]==list(ACTIONS) and len(d['actions'])==4,'four actual actions ordered')
 for i,action in enumerate(o['actions']):
  ad=d['actions'][i];record=read(ad['record']);log=read(ad['log'])
  need(json.loads(record)==action and action['name']==ad['name']==ACTIONS[i] and action['command']==commands[i],'whole original action/command '+ACTIONS[i])
  need(action['status']=='passed' and action['exit_code']==0 and action['wall_timeout'] is False,'actual original action passed')
  need(action['cpu_limit_seconds']==action['wall_limit_seconds']==1200 and action['address_space_limit_bytes']==8589934592 and action['LEAN_NUM_THREADS']=='1' and action['cpu_affinity']==[7],'original CPU7/resource boundary')
  need(action['LEAN_PATH']==str(ram/'lib') and action['cwd']==str(ram/'sources') and action['log']==str(attempt/(ACTIONS[i]+'.log')) and action['log_sha256']==ad['log']['sha256'],'original action paths/log identity')
  if i in (0,2,3):need(u.audit_axioms(log.decode(),eps)==o['axioms'],'actual original axiom prints '+ACTIONS[i])
 need(data['imported_audit'].decode()=='import '+n+'\n'+''.join('#print axioms '+e+'\n' for e in eps),'literal complete imported audit')
