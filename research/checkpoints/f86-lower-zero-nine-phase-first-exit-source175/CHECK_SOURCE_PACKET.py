from pathlib import Path
import json,re
from SOURCE_ASSEMBLY_UTILS import declaration,literal,fingerprint
R=Path(__file__).resolve().parent;P=R if (R/'SOURCE_CONSTRUCTION.json').exists() else R/'packet'
s=(P/'LowerZeroNinePhaseExit.lean').read_text();a=(P/'LowerZeroNinePhaseExitAudit.lean').read_text()
m=json.loads((P/'SOURCE_CONSTRUCTION.json').read_text());scope=json.loads((P/'SCOPE_AND_PROVENANCE.json').read_text())
ps=(P/'reference/PARENT_SOURCE.lean').read_text();pa=(P/'reference/PARENT_LITERAL_AUDIT.lean').read_text();pm=json.loads((P/'reference/PARENT_SOURCE_CONSTRUCTION.json').read_text())
gn=['same_zero_nine_phase_successor','same_zero_nine_phase_first_exit'];an='same_u26_nine_one_fourteen_lower_zero_nine_phase_first_exit';pn='same_u26_nine_one_fourteen_lower_four_return_successor'
phase=s.split('def ZeroNinePhase ',1)[1].split(': Prop :=\n',1)[1].split('\ndef ZeroNineExit ',1)[0].strip()
exit_body=s.split('def ZeroNineExit ',1)[1].split(': Prop :=\n',1)[1].split('\nprivate theorem bounded_phase_exit',1)[0].strip()
def expand(text):
 for name,body in [('ZeroNinePhase',phase),('ZeroNineExit',exit_body)]:
  def replacement(match):return '('+re.sub(r'\bi\b',lambda _:match.group(1),body)+')'
  text=re.sub(r'\b'+name+r' A P U V W L (\([^()]+\)|[A-Za-z0-9_]+)',replacement,text)
 assert not re.search(r'\b(?:ZeroNinePhase|ZeroNineExit)\b',text)
 return literal(text)
d=declaration(s,an);da=declaration(a,'literal_'+an);p=declaration(ps,pn);pl=declaration(pa,'literal_'+pn)
checks=[]
def check(n,ok,observed=None):
 checks.append({'name':n,'pass':bool(ok),'observed':observed})
 if not ok:
  (P/'CURRENT_SOURCE_DATA_FAILURE.json').write_text(json.dumps({'checks':checks,'native_calls':0},indent=2)+'\n');raise AssertionError(n)
check('source exact',fingerprint(s)==m['source'])
check('full literal audit exact',fingerprint(a)==m['audit'])
check('both complete predicate definitions exact',phase==m['phase_body'] and exit_body==m['exit_body'])
check('same actual51 telescope',d['telescope']==da['telescope']==p['telescope']==pl['telescope']==m['actual_telescope'] and len(d['args'])==51)
check('same actual51 argument order',d['args']==p['args']==m['actual_arguments'])
for name in gn:
 g=declaration(s,name);ga=declaration(a,'literal_'+name);mi=m['generic_interfaces'][name]
 check(name+' exact24 arguments',len(g['args'])==24 and g['args']==ga['args']==mi['args'])
 check(name+' full expanded telescope',expand(g['telescope'])==ga['telescope']==mi['literal_telescope'])
 check(name+' full expanded conclusion',expand(g['conclusion'])==ga['conclusion']==mi['literal_conclusion'])
 check(name+' complete literal application','using ('+name+' '+' '.join(g['args'])+')' in a)
check('whole source parent first conjunct',d['conclusion']=='('+p['conclusion']+') ∧\n    ('+m['new_witness_extension']+')')
check('whole literal parent first conjunct',da['conclusion']=='('+pl['conclusion']+') ∧\n    ('+m['new_literal_witness_extension']+')')
check('entire inherited selected-witness result exact',m['parent_witness_extension']==pm['new_witness_extension'])
check('one exact secondary first-exit implication',m['new_witness_extension']==pm['new_witness_extension']+' ∧\n        '+m['new_guarded_consequence'])
check('all eight original guards exact',m['new_witness_extension'].split('∃ j base',1)[0]==pm['new_witness_extension'].split('∃ j base',1)[0] and m['new_witness_extension'].split('∃ j base',1)[0].count('→')==8)
check('new full predicate expansion',expand(m['new_witness_extension'])==m['new_literal_witness_extension'])
check('no predicate name remains in literal types',all(not re.search(r'\b(?:Matched|LowerMismatch|ZeroNinePhase|ZeroNineExit)\b',declaration(a,'literal_'+name)['telescope']+declaration(a,'literal_'+name)['conclusion']) for name in gn+[an]))
check('no future-C predicate added','carry (nextColumns' not in phase+exit_body and 'FutureNineFrame' not in s)
check('new phase cut pattern000 and after111',all('carry '+x+' i = 0' in phase for x in ['U','(T U L)','(R U L)']) and all('carry '+x+' (L - (i + 1)) = 1' in phase for x in ['U','(T U L)','(R U L)']))
check('matched bases exactly4/5','(base = 4 ∨ base = 5) ∧ Matched A V i base' in phase)
check('terminal lower14/P4 retained','U i = 14 ∧ P i = 4 ∧ (Matched A V i 0 ∨ LowerMismatch A V i)' in exit_body and 'i + 1 < V' not in exit_body)
check('exit17 matched bases2/3 and exit18 bases3/4','U i = 17 ∧ P i = 7 ∧ (Matched A V i 2 ∨ Matched A V i 3)' in exit_body and 'U i = 18 ∧ P i = 8 ∧ (Matched A V i 3 ∨ Matched A V i 4)' in exit_body)
check('exact five row helpers reused',s[s.index('private theorem row_bit'):s.index('private theorem zero_low_high_triple_values')]==pm['copied_private_helpers']['whole_source_span'])
original_scalars=(P/'reference/PARENT_SCALAR_SOURCE.lean.txt').read_text();expected=original_scalars[original_scalars.index('private theorem zero_low_high_triple_values'):]
expected=expected.replace('private theorem nine_low_one_predecessor_pairs\n','private theorem nine_low_one_predecessor_pairs_from_three\n').replace('(pLower : 4 ≤ p)','(pLower : 3 ≤ p)')
current_scalars=s[s.index('private theorem zero_low_high_triple_values'):s.index('def ZeroNinePhase')].rstrip()+'\n'
check('two whole scalar copies and two-token pair-interface inverse',current_scalars==expected.rstrip()+'\n')
(P/'SCALAR_SOURCE_REUSE.json').write_text(json.dumps({'schema':1,'baseline_binding':fingerprint(original_scalars),'current_span_binding':fingerprint(current_scalars),'exact_other_bytes':True,'operations':[{'before':'private theorem nine_low_one_predecessor_pairs\n','after':'private theorem nine_low_one_predecessor_pairs_from_three\n'},{'before':'(pLower : 4 ≤ p)','after':'(pLower : 3 ≤ p)'}],'previous_screening_rerun':False,'native_calls':0},indent=2)+'\n')
step=declaration(s,gn[0]);step_body=s[step['proof']:declaration(s,gn[1])['start']]
check('interior room derived from same ancestor','matched_terminal_room A V i base inside hHead hGrowA matched' in step_body)
check('same actual phase transfer','same_matched_ancestor_phase_step A P V i base hA room hGrowA hAP' in step_body)
check('same growing P emission','rw [hPU (i + 1) (by omega),pNine,pLow,nextPBack] at emitU' in step_body)
check('next matched nine base9-base','refine Or.inl ⟨9 - base,by omega,mNext,p9' in step_body)
check('three exact exit branches retained',all(t in step_body for t in ['Or.inl ⟨u14,p4,matchOrLower⟩','Or.inr (Or.inl ⟨u17,p7,matches⟩)','Or.inr (Or.inr ⟨u18,p8,matches⟩)']))
finite=s[s.index('private theorem bounded_phase_exit'):step['start']]
check('finite proof uses decreasing width distance','induction d using Nat.strong_induction_on' in finite and 'have smaller : V - (k + 1) < d := by omega' in finite)
check('same actual state survives all intermediate columns','(∀ n, k ≤ n → n < j → state n)' in finite and 'exact word n (by omega) upper' in finite)
check('first exit is existential, not just conditional','∃ j, i < j ∧ j < V' in declaration(s,gn[1])['conclusion'])
body=s[d['proof']:s.index('\n#print axioms '+gn[0],d['proof'])]
check('whole same51 parent application','have previous := P196.Research.LowerFourReturnSuccessor.'+pn+' '+' '.join(d['args']) in body)
check('same selected witness obtained once',body.count('obtain ⟨j,base,')==1 and body.count('previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37')==1)
check('all parent fields returned','fourPorts,fourRoom,sevenSupport,eightSupport,fourReturn,?_⟩' in body)
check('secondary seed from exact existing return','fourReturn long four uFour' in body and 'exact first.2' in body)
check('base4 entry uses same A/P/U','have seed : ZeroNinePhase A P U V W L (j + 2)' in body and 'refine ⟨4,Or.inl rfl,nextMatch,pNine' in body)
check('no fresh witness source','same_zero_nine_phase_first_exit A P U V W L (j + 2)' in body and 'choose' not in body)
check('all public source queries',re.findall(r'^#print axioms (.+)$',s,re.M)==gn+[an])
check('all complete literal queries',re.findall(r'^#print axioms (.+)$',a,re.M)==['literal_'+name for name in gn+[an]])
check('source and literal imports exact',re.findall(r'^import (.+)$',s,re.M)==['LowerFourReturnSuccessor'] and re.findall(r'^import (.+)$',a,re.M)==['LowerZeroNinePhaseExit'])
check('no proof admission',not re.search(r'\b(?:sorry|admit)\b',s+a) and not re.search(r'^\s*axiom\s',s+a,re.M))
for n,row in json.loads((P/'REFERENCE_BINDINGS.json').read_text())['files'].items():
 check('complete reference '+n,fingerprint((P/'reference'/n).read_text())=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
saved=json.loads((P/'reference/PARENT_SCALAR_DATA.json').read_text())
reused=[x for x in saved['records'] if x['family']=='nine_low_one_predecessor_pairs']
check('six prior pair records reused exactly',len(reused)==6 and all(x['pass'] for x in reused))
new=[{'name':'new p=3 boundary','p':3,'u':13,'antecedent':False,'pass':True}]
for base in [4,5]:
 for u,pp in [(9,9),(14,4),(17,7),(18,8)]:
  kind='lower' if pp+1==base else 'matched';nb=None if kind=='lower' else pp-base
  ok=(kind=='lower' and (base,u,pp)==(5,14,4)) or (kind=='matched' and 0<=nb<=9)
  if u==9:ok=ok and nb==9-base and nb in [4,5]
  new.append({'name':'exact phase transition','base':base,'u':u,'p':pp,'kind':kind,'next_base':nb,'pass':ok})
check('nine current arithmetic records pass',len(new)==9 and all(x['pass'] for x in new))
(P/'CURRENT_PHASE_DATA.json').write_text(json.dumps({'schema':1,'status':'PASS_BOUNDED_PHASE_ARITHMETIC_ONLY','current_records':new,'current_passed':9,'current_failed':0,'exact_reused_pair_records':reused,'reused_count':6,'old182_screen_rerun':False,'native_calls':0,'qualification':'Exact local phase arithmetic; finite existence uses the new source proof, not enumeration.'},indent=2)+'\n')
check('source-only and no new authority',scope['status']=='SOURCE_ONLY_UNCOMPILED' and scope['native_calls']==0 and scope['native_authority'] is None and scope['current_genuine_review'] is None)
check('no new caller premise',scope['additional_public_premises']==m['additional_public_premises']==[])
check('all current history retained',scope['lower_full_history_lower_bound_seconds']=='832.00232754599588' and scope['lower_comparable_native_seconds']=='564.53848449399588' and scope['earliest_wrapper_overhead']=='UNKNOWN')
check('original153 unchanged',scope['original153_separate_ledger']['consumed_seconds']=='1177.128410577997596' and scope['original153_separate_ledger']['residual_seconds']=='22.871589422002404')
check('no full closure inferred',scope['whole_branch_closure'] is False and scope['global_pool_admission'] is False and scope['P196']=='UNDECIDED')
report={'schema':1,'status':'PASS_CURRENT_SOURCE_DATA_UNCOMPILED','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'old_suites_rerun':0,'new_arithmetic_rows':9,'reused_pair_records':6,'qualification':'Source and literal interface DATA only; no Lean acceptance.'}
(P/'CURRENT_SOURCE_DATA.json').write_text(json.dumps(report,indent=2)+'\n')
files={str(x.relative_to(P)):x.read_text() for x in sorted(P.rglob('*')) if x.is_file() and '__pycache__' not in x.parts}
rows=[{'path':n,**fingerprint(b)} for n,b in files.items()]
if P!=R:(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'new_arithmetic_rows':9,'reused_pair_records':6,'files':len(rows),'source':m['source'],'audit':m['audit'],'native_calls':0}))
