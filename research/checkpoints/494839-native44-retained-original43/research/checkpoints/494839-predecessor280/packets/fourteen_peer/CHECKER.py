from pathlib import Path
import json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/runtime_fourteen_future_peer/repair_and_trap';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin
checks=[]
def ck(n,v):
 checks.append({'name':n,'pass':bool(v)});assert v,n
def save(n,v):
 s=v if isinstance(v,str) else json.dumps(v,ensure_ascii=False,indent=2)+'\n';p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
B=R/'semantic_pending/runtime_fourteen_future_peer/packet';A=R/'runtime_pending/high17_fourteen/seed_existential_repair/packet';T=R/'runtime_pending/high17_fourteen/exclusion_packet'
at=(A/'COMPLETE_API.json').read_text();api=json.loads(at);tt=(T/'COMPLETE_API.json').read_text();ta=json.loads(tt);it=(A/'WHOLE_INVERSE.json').read_text();iv=json.loads(it)
old=(B/'source/Terminal17FourteenFutureAlgebra.lean').read_text();new=(A/'SOURCE.lean').read_text();closed=(T/'SOURCE.lean').read_text();oa=json.loads((B/'COMPLETE_API.json').read_text())
ck('old exact',pin(old)['git_blob']=='341f01a5db3e383d82aa10e2329b3b32a271f388');ck('new exact',pin(new)['git_blob']=='aca9218d98d4467f95e8e7083ec8480c271341b1');ck('closed exact',pin(closed)['git_blob']=='9481c0e7ab3ee0c2a7b89973aa660c2d06d4ae18')
ck('exact inverse',old.count(iv['edit']['before'])==1 and old.replace(iv['edit']['before'],iv['edit']['after'],1)==new and new.replace(iv['edit']['after'],iv['edit']['before'],1)==old)
orig={r['name']:r for r in oa['subjects'][0]['own']}
for r in api['subjects'][0]['own']:ck(r['name']+' exact ordinary block',r==orig[r['name']])
ck('actual original API fields unchanged',all(api['subjects'][1][k]==v for k,v in oa['subjects'][1].items()))
ck('additive whole actual source exact',api['subjects'][1]['whole_source']==(B/'source/Terminal17FourteenFutureActual.lean').read_text())
for p in [r'^import .+$',r'^set_option .+$',r'^#print axioms .+$']:ck('controls '+p,re.findall(p,old,re.M)==re.findall(p,new,re.M))
ck('constructive three decisions',all(t in iv['edit']['after'] for t in ['cases decision 0 with','cases decision 1 with','cases decision 2 with','rcases choices t with z | o | two']))
ck('no oracle in changed body',not any(t in iv['edit']['after'] for t in ['Classical','native_decide','sorry','admit']))
for label,data in [('repair',api),('trap',ta)]:
 sources={w['module']:w for w in data['whole_sources']}
 for w in sources.values():ck(label+':'+w['module']+' whole identity',pin(w.get('text',w.get('source_text')))==w['pin'])
 for r in data['called']:
  w=sources[r['module']];s=w.get('text',w.get('source_text'));n=label+':'+r['module']+'.'+r['name'];ck(n+' source',w['pin']==r['source']);ck(n+' whole',s.count(r['whole_declaration'])==1 and pin(r['whole_declaration'])==r['pin']);ck(n+' header',r['whole_declaration'].startswith(r['header']))
 if label=='trap':ck('accepted moving dual source',sources['P196.W20ScalarT240.MovingColumnDualTrap']['pin']['git_blob']=='fcb6b9c920b45743bea0b3894d4288acc1af2697')
ck('same actual two edges',all(t in closed for t in ['edgeB width ((base+20)-1) (rows.getD (base+19) [])','edgeB width (base+20) (rows.getD (base+20) [])','(rows.getD (base+21) [])=true']))
ck('low cut handles both true inputs','exact low_exit_one _ (leftLow_le_one _ _)' in closed)
ck('same previous digit','rw [value20,cut20]' in closed and '(scalarCarry (base+20)) 6)%10=9' in closed)
ck('moving C depth and endpoint','(scalarCarry ((base+20+1)%240)) (6-1)=0' in closed)
ck('positive cut6 including width equality','6 (by decide) hw lo cut20 nextCut prevB' in closed)
ck('retained actual selection',all(t in closed for t in ['p.original.q20.trans (selected_row20 x a b c p.source_case p.middle_one)','p.original.dcut.symm.trans p.next_zero','p.original.ecut.symm.trans p.tail_zero']))
ck('width internally derived','Terminal11LowWidthBoundary.caps_low11_width_six' in closed)
ck('no proof bypass',not any(re.search(p,closed) for p in [r'\bsorry\b',r'\badmit\b',r'^axiom\b',r'native_decide']))
ap=save('REPAIR_COMPLETE_API.json',at);tp=save('TRAP_COMPLETE_API.json',tt);ip=save('WHOLE_INVERSE.json',it);save('source/Terminal17FourteenFutureAlgebra.lean',new);save('source/Terminal17FourteenFutureActual.lean',(B/'source/Terminal17FourteenFutureActual.lean').read_text());save('source/Terminal17FourteenExcluded.lean',closed);save('ORIGINAL_DIAGNOSTICS.json',(A/'ORIGINAL_DIAGNOSTICS.json').read_text())
review=save('REVIEW.json',{'status':'INDEPENDENT_REPAIR_AND_SAME_ROW_TRAP_REVIEW_CLOSED_NO_AMENDMENT','subjects':[pin(new),api['subjects'][1]['pin'],pin(closed)],'prior_peer_handoff':'c975d9dcbdb66415cbc5c2f3fad8e568bf324fea','prior_peer_index':'fbe2be71fa875f98592ff6b52bf9e898c8c33d95','repair_api':ap,'trap_api':tp,'inverse':ip,'findings':['The SeedGate successor changes only one private Decidable instance body. All18 ordinary pure declarations, all predicates/statements, imports/options/prints and the frozen actual adapter remain exact.','The finite existential is constructed from decisions for P(0),P(1),P(2). The negative branch refutes every Fin3 witness via exhaustive equality cases. The original implication and six closed seed/tail decision statements are unchanged; no classical oracle is introduced.','The same-row mathematical review of e47 remains the prior closed312-check peer. Failed341f is retained with its precise Decidable synthesis error, rejected seed audit and three clean other audits; those prints do not constitute module acceptance.','The new actual obstruction selects literal Q20[12,15,9,3,10,9] from the two retained sixth/carry cases and H19cut6one, preserving arbitrary actual H18cut6. H20cut6zero and H21cut5zero are direct fields of the original witness.','At moving20/cut6, the SAME actual edges19->20 and20->21 give lowB=1 for either true initial leftLow bit, highB=0, highC(index5)=0 and previous high digit9. The C scalar endpoint is exactly scalarCarry((t+1)%240).','The accepted moving dual theorem permits positive i<=width, so width6 is included without a missing final-column hypothesis. The public original low11/high13/fifth17=14 caller derives width6 internally.','No mathematical/caller amendment is identified. Root retains sole native ownership of changed aca and unchanged e47/9481; this source peer adds no native approval gate.'],'checks':{'passed':len(checks),'failed':0},'native_qualification':'Failed341f retained; aca/e47/9481 have no accepted outcome claimed in this snapshot.','reviewer_native_calls':0,'reviewer_query_calls':0,'source_edits':0})
save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});save('CHECKER.py',Path(__file__).read_text());save('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json']};index=save('INDEX.json',{'files':files});handoff=save('HANDOFF.json',{'status':'INDEPENDENT_REPAIR_AND_ACTUAL_TRAP_PEER_CLOSED','subjects':[pin(new),api['subjects'][1]['pin'],pin(closed)],'review':review,'index':index,'repair_api':ap,'trap_api':tp,'inverse':ip,'checks':{'passed':len(checks),'failed':0},'files':len(files)+2,'native_owner':'Root','reviewer_native_calls':0,'reviewer_query_calls':0});print(json.dumps({'handoff':handoff,'index':index,'review':review,'checks':len(checks),'files':len(files)+2}))
