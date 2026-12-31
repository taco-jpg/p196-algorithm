#!/usr/bin/env python3
"""Independent read-only source/API/custody review; never invokes Lean or checker."""
from pathlib import Path
import hashlib,json,re,sys
ROOT=Path(__file__).resolve().parent
AUTHOR=Path('/workspace/library-files/p196-root95-four-four-zero-two-source-5c8c105226cc')
SUP=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc/root95-sixteen-sixteen-unused-native-retry-v2')
TARGET='P196.Direct196Overflow.BFourFourZeroTwoReturn'
NS='Direct196Overflow.BFourFourZeroTwoReturn'
DONOR='P196.Direct196Overflow.BSixteenSixteenReturn'
OFFICIAL=Path('/workspace/library-files/p196-root94-runtime-recovery-5c8c105226cc/official/lean-4.19.0-linux/src/lean/Lean/PrivateName.lean')
checks=[]
def pin_bytes(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def pin(p):return {'path':str(p),**pin_bytes(p.read_bytes())}
def check(name,ok,detail=None):checks.append({'name':name,'passed':bool(ok),'detail':detail})
def verify(p,expected,label):
 a=pin(p)
 for k in ('bytes','sha256','git_blob'):check(label+'.'+k,a[k]==expected[k],{'expected':expected[k],'actual':a[k]})
 return a
def no_comments(s):
 s=re.sub(r'/-[\s\S]*?-/', '',s)
 return re.sub(r'--[^\n]*','',s)
def norm(s):return re.sub(r'\s+','',no_comments(s))
def decl(s,n,kind='theorem',private=False):
 start=re.search(r'(?m)^'+('private ' if private else '')+kind+r' '+re.escape(n)+r'\b',s)
 if not start:raise ValueError('missing declaration '+n)
 tail=s[start.start():];offset=start.end()-start.start()
 nxt=re.search(r'(?m)^(?:private (?:theorem|def) |theorem |def |end |/--)',tail[offset:])
 return tail[:offset+nxt.start()] if nxt else tail
def header(s,n):
 x=decl(s,n);return x[:x.index(':=')].strip()
def imports(s):return re.findall(r'(?m)^import\s+([\w.]+)\s*$',s)
packet=json.loads((AUTHOR/'packet_map.json').read_text())
check('exact_author_packet_map',pin(AUTHOR/'packet_map.json')['git_blob']=='5f63324e1be716ad1602886400b417f4aede1a83')
check('six_original_payloads',len(packet['payloads'])==6)
for i,row in enumerate(packet['payloads']):verify(Path(row['path']),row,'payload'+str(i))
source=(AUTHOR/'BFourFourZeroTwoReturn.lean').read_text()
audit=(AUTHOR/'BFourFourZeroTwoReturn.full2.audit.lean').read_text()
plan=json.loads((AUTHOR/'dependency_plan.json').read_text())
base=json.loads((SUP/'input/providers.json').read_text())
verify(SUP/'input/providers.json',plan['base_provider_selection'],'base126')
check('base126_count',len(base['providers'])==126)
check('exact127_count',len(plan['providers'])==127 and plan['provider_count']==127 and plan['p196_node_count']==128)
check('unchanged126_provider_records',{k:v for k,v in plan['providers'].items() if k!=DONOR}==base['providers'])
check('new_provider_only1616',set(plan['providers'])-set(base['providers'])=={DONOR})
check('target_imports_exact',imports(source)==plan['target']['imports']==['Lean',DONOR])
check('source_public_endpoints_exact',re.findall(r'(?m)^theorem\s+(\w+)',no_comments(source))==['actual_thirteen_zero_zero_impossible','previous_four_four_zero_or_two'])
check('source_public_predicate_exact',re.findall(r'(?m)^def\s+(\w+)',no_comments(source))==['FourFourEarlierAt'])
privates=re.findall(r'(?m)^private theorem\s+(\w+)',no_comments(source))
check('four_target_specific_private_proofs_only',privates==['nongrowing_zero_two_at','nongrowing_four_four_ports','nongrowing_thirteen_zero_zero_impossible','growing_four_four_ports'])
check('source_options_exact',re.findall(r'(?m)^set_option (.+)$',source)==['autoImplicit false','Elab.async false','maxRecDepth 20000','maxHeartbeats 1000000'])
check('audit_option_exact',re.findall(r'(?m)^set_option (.+)$',audit)==['autoImplicit false'])
check('no_admissions_or_evaluation',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b|#eval',no_comments(source)+'\n'+no_comments(audit)))
expected_headers={
'actual_thirteen_zero_zero_impossible':'''theorem actual_thirteen_zero_zero_impossible
(t n : Nat) (d : Nat → Nat) (room : 4≤n)
(can : Canonical (orbit 196 t) d n)
(head : wordPrefix (columnSum d n) 3=[13,0,0]) : False''',
'previous_four_four_zero_or_two':'''theorem previous_four_four_zero_or_two
(t n v : Nat) (d : Nat → Nat) (vbit : v<2) (room : 5≤n)
(can : Canonical (orbit 196 t) d n)
(head : wordPrefix (columnSum d n) 3=[4,4,2*v]) :
FourFourEarlierAt t n v d'''
}
for n,h in expected_headers.items():check('complete_public_header.'+n,norm(header(source,n))==norm(h))
expected_audits=[
'''#check (_root_.Direct196Overflow.BFourFourZeroTwoReturn.actual_thirteen_zero_zero_impossible :
(t n : Nat) → (d : Nat → Nat) → 4≤n → Canonical (orbit 196 t) d n →
wordPrefix (columnSum d n) 3=[13,0,0] → False)''',
'''#check (_root_.Direct196Overflow.BFourFourZeroTwoReturn.previous_four_four_zero_or_two :
(t n v : Nat) → (d : Nat → Nat) → v<2 → 5≤n → Canonical (orbit 196 t) d n →
wordPrefix (columnSum d n) 3=[4,4,2*v] →
_root_.Direct196Overflow.BFourFourZeroTwoReturn.FourFourEarlierAt t n v d)''',
'''#check (_root_.Direct196Overflow.BFourFourZeroTwoReturn.FourFourEarlierAt :
Nat → Nat → Nat → (Nat → Nat) → Prop)'''
]
for i,x in enumerate(expected_audits):check('complete_audit_type.'+str(i),norm(x) in norm(audit))
check('audit_exact_three_type_assertions',len(re.findall(r'(?m)^#check ',audit))==3)
body=source.split('def FourFourEarlierAt ',1)[1].split(':=',1)[1].split('/-- Preserve both modes',1)[0].strip()
rhs=audit.split('FourFourEarlierAt t n v d =',1)[1].split(':= rfl',1)[0]
rhs=no_comments(rhs).strip()
check('complete_predicate_body_rfl',rhs.startswith('(') and rhs.endswith(')') and norm(rhs[1:-1])==norm(body))
check('one_complete_predicate_example',len(re.findall(r'(?m)^example ',audit))==1)
ep=[NS+'.actual_thirteen_zero_zero_impossible',NS+'.previous_four_four_zero_or_two',NS+'.FourFourEarlierAt']
for label,text in [('source',source),('audit',audit)]:check(label+'_three_axiom_endpoints',re.findall(r'(?m)^#print axioms\s+(\S+)',text)==ep)
check('two_theorems_one_definition_in_plan',plan['target']['theorem_endpoints']==ep[:2] and plan['target']['definition_endpoints']==ep[2:] and plan['target']['full_theorem_assertions']==2 and plan['target']['definition_signatures']==1 and plan['target']['definition_body_assertions']==1 and plan['target']['axiom_endpoint_count']==3)
main=decl(source,'previous_four_four_zero_or_two')
check('one_main_predecessor_selection',main.count('ZeroGapASecondActual.previous_columns')==1)
check('original_room_and_clock_derived',all(x in main for x in ['actual_width_five_three t n d room can','have roomR : 4≤R := by omega','by omega,next,mapR']))
check('no_structured_fourth_entry_guard','columnSum d n 3' not in header(source,'previous_four_four_zero_or_two'))
check('growing_and_nongrowing_both_retained','exact Or.inl' in main and 'exact Or.inr' in main)
check('width4_corner_present','R=4 → v=0 ∧ a=1 ∧ b=1 ∧ f=1 ∧ columnSum r R 3=13' in body)
check('width5_corner_present','R=5 → v=1 ∧ a=0 ∧ b=0 ∧ f=0 ∧ columnSum r R 3=0' in body)
check('v1_width_bound_only_conditional','(v=1 → 5≤R)' in body)
check('same_full_map_present','(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)' in body)
for n in range(1,5):check('both_exact_cut'+str(n),body.count('actualState R (columnSum r R) '+str(n)+'=')==2)
macro_re=r'macro "([^"]+)" : term =>\s*pure \(mkIdent \(mkPrivateNameCore\s*'+chr(96)+r'([\w.]+)\s*'+chr(96)+r'([\w.]+)\)\)'
aliases=re.findall(macro_re,source)
expected_alias={
'accepted44NgInverse':'nongrowing_inverse_at','accepted44NgCut':'nongrowing_next_cut',
'accepted44GrowingCut':'growing_next_cut','accepted44GrowingEmission':'growing_emission',
'accepted44FourthPorts':'fourth_ports','accepted44ActualNg':'actual_nongrowing_relation',
'accepted44ZeroHighSource':'zero_high_one_source','accepted44NgCell':'nongrowing_cell_at',
'accepted44NineOrder':'nine_reverse_order'}
check('ten_private_aliases',len(aliases)==10 and len({a[0] for a in aliases})==10)
donor_source=Path(plan['providers'][DONOR]['source']['path']).read_text()
zero_module='P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext'
zero_source=(SUP/'stage/sources'/Path(zero_module.replace('.','/')+'.lean')).read_text()
donor_blocks={}
for alias,module,name in aliases:
 leaf=name.rsplit('.',1)[1]
 if alias in expected_alias:
  check('alias_owner.'+alias,module==DONOR and name=='Direct196Overflow.BSixteenSixteenReturn.'+expected_alias[alias]);text=donor_source
 else:
  check('zero_alias_owner',alias=='accepted44ZeroPorts' and module==zero_module and name=='Actual196TwoFourteenOuterOneZero.zero_zero_ports');text=zero_source
 block=decl(text,leaf,private=True)
 donor_blocks[alias]={'module':module,'full_name':name,'resolved_name':'_private.'+module+'.0.'+name,'complete_declaration':block}
 check('private_declaration_exists.'+alias,bool(block))
 check('no_copied_helper_definition.'+alias,not re.search(r'(?m)^private theorem '+re.escape(leaf)+r'\b',source))
official=OFFICIAL.read_text()
check('official_private_name_formula','Name.mkNum (privateHeader ++ mainModule) 0 ++ n' in official)
check('official_private_header','def privateHeader : Name := '+chr(96)+'_private' in official)
provider_rows=[];actual_imports={}
for m,row in plan['providers'].items():
 sourcep=SUP/'stage/sources'/Path(m.replace('.','/')+'.lean');objectp=SUP/'stage/lib'/Path(m.replace('.','/')+'.olean')
 sp=verify(sourcep,row['source'],'provider_source.'+m);op=verify(objectp,row['object'],'provider_object.'+m)
 actual_imports[m]=imports(sourcep.read_text())
 check('provider_imports.'+m,actual_imports[m]==row['imports'])
 provider_rows.append({'module':m,'source':sp,'object':op,'imports':actual_imports[m],'authority':row.get('original_authority',row.get('origin','EXACT_ORIGINAL_RECORD'))})
actual_imports[TARGET]=imports(source)
order=plan['full_graph_order'];pos={m:i for i,m in enumerate(order)}
check('exact_full_graph_members',len(order)==128 and set(order)==set(plan['providers'])|{TARGET})
check('topological_provider_order',plan['topological_order']==order[:-1] and order[-1]==TARGET)
external=set()
for m,ims in actual_imports.items():
 for dep in ims:
  if dep.startswith('P196.'):check('topological_edge.'+m+'->'+dep,dep in pos and pos[dep]<pos[m])
  else:external.add(dep)
check('only_explicit_external_roots',external=={'Lean','Std'} and plan['standard_roots']==['Lean','Std'])
seen=set()
def visit(m):
 if m in seen:return
 seen.add(m)
 for dep in actual_imports[m]:
  if dep.startswith('P196.'):visit(dep)
visit(TARGET)
check('minimal_exact_reachable_closure',seen==set(order))
newrow=plan['providers'][DONOR];ev=newrow['evidence']
for k in ('outcome','accepted_registry','completion','raw_object_carrier'):verify(Path(ev[k]['path']),ev[k],'accepted1616_evidence.'+k)
outcome=json.loads(Path(ev['outcome']['path']).read_text())
check('accepted1616_status',outcome['status']=='SCOPED_RESEARCH_ACCEPTANCE')
check('accepted1616_exact_tuple',all(outcome[k][p]==newrow[k][p] for k in ('source','object') for p in ('bytes','sha256','git_blob')))
check('accepted1616_four_actions',len(outcome['actions'])==4 and [x['name'] for x in outcome['actions']]==['strict-build','official-same-object-replay','imported-axiom-audit','full-type-audit'] and all(x['status']=='passed' and x['exit_code']==0 and not x['wall_timeout'] for x in outcome['actions']))
check('accepted1616_actions_literal',ev['gate_actions']==outcome['actions'])
check('accepted1616_axioms_literal',ev['axioms']==outcome['axioms'] and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in outcome['axioms'].values()))
for a in outcome['actions']:
 check('accepted1616_original_log.'+a['name'],hashlib.sha256(Path(a['log']).read_bytes()).hexdigest()==a['log_sha256'])
 check('accepted1616_original_limits.'+a['name'],a['cpu_limit_seconds']==a['wall_limit_seconds']==1200 and a['address_space_limit_bytes']==8589934592 and a['LEAN_NUM_THREADS']=='1')
historical=[];canonical_history=[];original84=[]
for m,row in base['providers'].items():
 ev0=row.get('evidence',{})
 if row.get('origin')=='ORIGINAL128':
  original84.append(m)
  check('original84_binding_retained.'+m,'historical_binding' in ev0)
 elif ev0.get('original_gate_count')==3:
  historical.append(m)
  check('historical_three_gate_qualification.'+m,ev0['historical_wall_seconds']==1210 and ev0['fourth_gate_imputed'] is False and ev0['canonical_adoption_imputed'] is False and len(ev0['actions'])==3)
 elif ev0.get('kind')=='ORIGINAL_RESEARCH_THREE_GATES_1210S':
  historical.append(m)
  check('historical_stage_qualification.'+m,len(ev0['stages'])==3 and ev0['full_type_gate_imputed'] is False and ev0['canonical_adoption_imputed'] is False and all(a['exit_code']==0 and a['wall_seconds']==1210 for a in ev0['stages']))
 elif row.get('origin')=='HISTORICAL_RESEARCH_THREE_GATES_RESTORE_ONLY':
  historical.append(m);join=ev0['authority_join'];record=ev0['original_plan_record']['record']
  if m=='P196.Actual196FourteenSourceEighteenZeroRestriction':
   original_format=(ev0['original_plan_record']['authority_kind']=='ROOT_NATIVE_FULL_STRICT_REPLAY_IMPORTED_ENDPOINTS' and record['status']=='ROOT_NATIVE_FULL_STRICT_REPLAY_IMPORTED_ENDPOINTS' and record['module']==m)
  else:
   original_format=(record['status']=='PASSED' and len(record['stages'])==2 and bool(record['strict_result']))
  check('historical_nested_qualification.'+m,join['classification']=='HISTORICAL_RESEARCH_THREE_GATES' and join['full_type_gate_claimed'] is False and join['canonical_adoption_claimed'] is False and join['original_limits']['wall_seconds']==1210 and original_format and ev0['new_proof_actions']==0 and ev0['new_admission'] is False)
 elif row.get('origin')=='HISTORICAL_CANONICAL_RECORD_REUSE_RESTORE_ONLY':
  canonical_history.append(m);join=ev0['authority_join']
  root_native={'P196.Actual196FourteenSourceEighteenBranch','P196.Actual196FourteenSourceEighteenModes','P196.Actual196FourteenSourceEighteenRestriction'}
  expected_kind='ROOT_NATIVE_FULL_STRICT_REPLAY_IMPORTED_ENDPOINTS' if m in root_native else 'HISTORICAL_CANONICAL_REGISTRY_261'
  check('historical_canonical_registry_qualification.'+m,join['classification']=='HISTORICAL_CANONICAL_RECORD_REUSE' and join['new_adoption'] is False and ev0['original_plan_record']['authority_kind']==expected_kind and ev0['new_proof_actions']==0 and ev0['new_admission'] is False)
 else:check('recognized_retained_authority.'+m,False,sorted(ev0))
check('historical_research29_retained',len(historical)==29,{'count':len(historical)})
check('historical_canonical13_retained',len(canonical_history)==13,{'count':len(canonical_history)})
check('additional_historical42_retained',len(historical)+len(canonical_history)==42)
check('original84_retained',len(original84)==84)
check('new_limits_exact',plan['limits']=={'seconds_per_action':1200,'address_space_bytes':8589934592,'threads':1})
check('allowed_axioms_exact',plan['allowed_axioms']==['propext','Classical.choice','Quot.sound'])
check('no_provider_replay_claim',plan['accepted_dependency_rebuilds']==plan['accepted_dependency_replays']==0)
assess=json.loads((ROOT/'mathematical_assessments.json').read_text())
failed=[x for x in checks if not x['passed']]
report={'schema':'p196.FourFourZeroTwoReturn.independent-source-api-review.v1','status':'SOURCE_API_REVIEW_PASS_NATIVE_PENDING' if not failed else 'SOURCE_API_REVIEW_FINDINGS',
'candidate_author':'/root','reviewer':'/root/lean_environment','reviewer_candidate_authorship':False,'reviewer_candidate_repair_authorship':False,
'disclosure':'Reviewer previously reviewed1616 and prepared its controls. No candidate44 source/repair authorship. Existing provider proofs are not rerun.',
'checks_passed':len(checks)-len(failed),'checks_failed':len(failed),'unresolved_findings':failed,'mathematical_assessments':assess,
'source':pin(AUTHOR/'BFourFourZeroTwoReturn.lean'),'audit':pin(AUTHOR/'BFourFourZeroTwoReturn.full2.audit.lean'),'author_packet_map':pin(AUTHOR/'packet_map.json'),'dependency_plan':pin(AUTHOR/'dependency_plan.json'),
'full_theorem_assertions':2,'definition_signatures':1,'definition_body_assertions':1,'axiom_endpoints':ep,
'checks':checks,'source_complete':source,'audit_complete':audit,'full_public_headers':{n:header(source,n) for n in expected_headers},
'predicate_body_complete':body,'official_private_name_source':{'pin':pin(OFFICIAL),'complete_body':official},'donor_aliases':donor_blocks,
'provider_count':127,'graph_node_count':128,'provider_pairs':provider_rows,'historical_three_gate_modules':historical,'historical_canonical_registry_modules':canonical_history,'original84_modules':original84,
'accepted1616_outcome':outcome,'native_actions':0,'candidate_edits':0,'accepted_provider_rebuilds':0,'accepted_provider_replays':0,'original_transition_queries':0,'finite_orbit_enumeration':0}
(ROOT/'review.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
(ROOT/'checks.json').write_text(json.dumps({'passed':len(checks)-len(failed),'failed':len(failed),'checks':checks},indent=2,ensure_ascii=False)+'\n')
(ROOT/'graph.json').write_text(json.dumps({'provider_count':127,'node_count':128,'external_roots':sorted(external),'topological_order':order,'provider_pairs':provider_rows,'historical_three_gate_modules':historical,'historical_canonical_registry_modules':canonical_history,'original84_modules':original84,'new_native_actions':0},indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'passed':report['checks_passed'],'failed':report['checks_failed'],'assessments':len(assess),'report':pin(ROOT/'review.json'),'findings':failed},indent=2))
sys.exit(1 if failed else 0)
