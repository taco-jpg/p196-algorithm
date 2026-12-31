from pathlib import Path
import json,re,hashlib
W=Path(__file__).resolve().parent
def read(p):return json.loads(Path(p).read_text())
def pin(p):
 p=Path(p);b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def ident(p):return {k:p[k]for k in ['bytes','sha256','git_blob']}
def imports(s):return re.findall(r'^import\s+(\S+)\s*$',s,re.M)
checks=[]
def check(name,ok,detail=None):checks.append(dict(name=name,pass_=bool(ok),detail=detail))
P=read(W/'dependency_plan.json');types=read(W/'public_types.json');obs=read(W/'provider_source_observations.json')
for m,t in P['targets'].items():
 s=Path(t['source']['path']).read_text();a=Path(t['audit']['path']).read_text();short=m.split('.')[-1];T=types[short]
 check(m+':source_pin',ident(pin(t['source']['path']))==ident(t['source']))
 check(m+':audit_pin',ident(pin(t['audit']['path']))==ident(t['audit']))
 check(m+':imports',imports(s)==t['imports'])
 check(m+':full2',len(re.findall(r'^theorem ',s,re.M))==2)
 check(m+':one_predicate',len(re.findall(r'^def ',s,re.M))==1)
 check(m+':audit_counts',len(re.findall(r'^example ',a,re.M))==3 and len(re.findall(r'^#check ',a,re.M))==1)
 check(m+':axiom_prints',re.findall(r'^#print axioms (.+)$',s,re.M)==t['theorem_endpoints']+t['definition_endpoints'] and re.findall(r'^#print axioms (.+)$',a,re.M)==t['theorem_endpoints']+t['definition_endpoints'])
 check(m+':no_admission',not re.search(r'\b(sorry|admit|by_contra|native_decide)\b|^axiom ',s,re.M))
 check(m+':no_previous_columns','previous_columns'not in s)
 check(m+':options',all(x in s and x in a for x in ['set_option autoImplicit false','set_option Elab.async false','set_option maxHeartbeats 1000000']))
 for name,row in T['full_types'].items():
  check(name+':full_header',row['header']in s)
  check(name+':whole_audit_assertion',row['audit_assertion']in a)
 for name,row in T['predicates'].items():
  check(name+':expanded_body',row['rhs']in s)
  check(name+':arrow_signature',row['signature']in a)
  check(name+':whole_rfl',row['audit_body']in a)
for inv in read(W/'definition_inverse.json'):
 check(inv['new_definition']+':selected_body_literal',inv['original_selected_body']==inv['new_selected_body'])
 check(inv['new_definition']+':whole_inverse',inv['reconstructed_rhs']==inv['original_rhs'])
 text=next(Path(t['source']['path']).read_text()for t in P['targets'].values()if inv['new_definition']in Path(t['source']['path']).read_text())
 check(inv['new_definition']+':new_rhs_literal',inv['new_rhs']in text)
core=(W/'BSixFourteenFifteenFourthSelected.lean').read_text();thin=(W/'BThirteenNineElevenFourthSelected.lean').read_text();donor=(W/'reference/fourth/source.lean').read_text()
check('one_private_alias',core.count('mkPrivateNameCore')==1 and 'mkPrivateNameCore'not in thin)
check('exact_private_donor',all(x in core for x in ['`P196.Direct196Overflow.BSixFourteenFifteenFourth','`Direct196Overflow.BSixFourteenFifteenFourth.three_seven_seven_fourth_le_thirteen']))
check('exact_donor_exists','private theorem three_seven_seven_fourth_le_thirteen\n    (t n : Nat) (d : Nat → Nat)\n    (h : BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt t n d) :\n    columnSum d n 3≤13 := by' in donor)
check('no_copied_donor_proof','private theorem three_seven_seven_fourth_le_thirteen'not in core)
check('new_scalar_helpers_only',re.findall(r'^private theorem (\w+)',core,re.M)==['selected_growing_fourth','selected_nongrowing_nine'])
check('unused_private_fbit_marked','(_fbit : f<2)'in core)
check('reverse_port_used','reverseNat emission'in core)
check('all_growing_outputs','Y=6 ∨ Y=7 ∨ Y=8'in core)
check('whole_growing_refinement_retained','FifteenEightSevenFourthAt (t-1) R 0 1 r ∧'in core and 'exact ⟨extended,current⟩'in core)
check('conditional_nine','(columnSum d n 3=9 →'in core)
check('nongrowing_nine_ports','wordPrefix (columnSum r R) 4=[3,7,7,9]'in core and 'carry (columnSum r R) 4=0 ∧ carry (columnSum r R) (R-4)=1'in core)
check('own_width_7_and_8','show R=7 ∨ R=8 by omega'in core and 'adR.2.2.2.2 3'in core and 'show R-4=4 by omega'in core)
check('thin_old_s_witness_projection','⟨canR,headR,roomR,clockR,s,S,details⟩'in thin)
check('thin_parent_body_kept','⟨body,oldBoundary⟩'in thin)
check('thin_corner_conditional','(l=1 → columnSum r R 3=9 ∧ c=0 ∧ columnSum d n 3=9 ∧ 9≤n)'in thin)
check('old_selector_core_once',core.count('(BSixFourteenFifteenReturn.previous_six_fourteen_fifteen t n d room can head)')==1)
check('old_selector_thin_once',thin.count('(BThirteenNineElevenBoundary.previous_thirteen_nine_eleven_boundary')==1)
PF=read(W/'reference/fourth/dependency_plan.json');PB=read(W/'reference/boundary/dependency_plan.json')
for m,row in PF['providers'].items():check(m+':original131_full_record',P['accepted_providers'][m]==row)
for m,row in P['accepted_providers'].items():
 check(m+':source_observation',ident(obs[m]['actual_source'])==ident(row['source']))
 check(m+':actual_imports',obs[m]['imports']==row['imports'])
 check(m+':no_object_read',obs[m]['object_bytes_read']is False)
 check(m+':graph_edges',P['graph'][m]==row['imports'])
for m,row in P['pending_parents'].items():
 check(m+':pending_label',row['status']=='SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE')
 check(m+':source_identity',ident(pin(row['source']['path']))==ident(row['source']))
 check(m+':audit_identity',ident(pin(row['audit']['path']))==ident(row['audit']))
 check(m+':actual_imports',imports(Path(row['source']['path']).read_text())==row['imports'])
for m,refs in P['additive_parent_acceptances'].items():
 row=P['accepted_providers'][m];registry=read(refs['registry']['path']);outcome=read(refs['outcome']['path'])
 check(m+':registry_literal',registry[m]==row['original_registry_entry'])
 check(m+':outcome_source',ident(outcome['source'])==ident(row['source']))
 check(m+':outcome_object_metadata',ident(outcome['object'])==ident(row['object']))
 check(m+':original_four_passed',len(outcome['actions'])==4 and all(a['status']=='passed'and a['exit_code']==0 for a in outcome['actions']))
for m,ds in P['graph'].items():check(m+':edges_resolve',all(d in P['graph']or d in ['Lean','Std']for d in ds))
for m,c in P['contexts'].items():
 order=c['topological_order'];pos={v:i for i,v in enumerate(order)}
 check(m+':topological',len(order)==len(pos)and all(d in ['Lean','Std']or d in pos and pos[d]<pos[v]for v in order for d in P['graph'][v]))
 check(m+':context_counts',c['accepted_provider_count']==sum(v in P['accepted_providers']for v in order)and c['pending_parent_count']==sum(v in P['pending_parents']for v in order)and c['new_target_count']==sum(v in P['targets']for v in order))
check('exact_union_counts',len(P['accepted_providers'])==135 and len(P['pending_parents'])==3 and len(P['targets'])==2 and len(P['graph'])==140)
check('native_zero',all(P[k]==0 for k in ['native_actions','provider_replays','provider_restorations','provider_object_reads','original_transition_queries']))
fails=[x for x in checks if not x['pass_']]
report=dict(status='AUTHOR_STATIC_PASS_SOURCE_ONLY'if not fails else'AUTHOR_STATIC_FINDING',passed=len(checks)-len(fails),failed=len(fails),checks=checks,independent_peer=False,native_actions=0,provider_replays=0,transition_queries=0,qualification='Static author checks are not Lean elaboration, independent review or acceptance.')
(W/'author_checks.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(passed=report['passed'],failed=report['failed'],findings=fails),indent=2))
if fails:raise SystemExit(1)
