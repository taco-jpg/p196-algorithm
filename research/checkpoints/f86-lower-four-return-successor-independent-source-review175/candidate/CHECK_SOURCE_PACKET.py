from pathlib import Path
import json,re,itertools
from SOURCE_ASSEMBLY_UTILS import declaration,literal,fingerprint
R=Path(__file__).resolve().parent;P=R if (R/'SOURCE_CONSTRUCTION.json').exists() else R/'packet'
s=(P/'LowerFourReturnSuccessor.lean').read_text();a=(P/'LowerFourReturnSuccessorAudit.lean').read_text()
m=json.loads((P/'SOURCE_CONSTRUCTION.json').read_text());scope=json.loads((P/'SCOPE_AND_PROVENANCE.json').read_text())
ps=(P/'reference/PARENT_SOURCE.lean').read_text();pa=(P/'reference/PARENT_LITERAL_AUDIT.lean').read_text();pm=json.loads((P/'reference/PARENT_SOURCE_CONSTRUCTION.json').read_text())
gn='same_four_zero_matched_five_successor';an='same_u26_nine_one_fourteen_lower_four_return_successor';pn='same_u26_nine_one_fourteen_lower_large_exit_support'
g=declaration(s,gn);d=declaration(s,an);ga=declaration(a,'literal_'+gn);da=declaration(a,'literal_'+an);p=declaration(ps,pn);pl=declaration(pa,'literal_'+pn)
checks=[]
def check(n,ok,observed=None):
 checks.append({'name':n,'pass':bool(ok),'observed':observed})
 if not ok:
  (P/'CURRENT_SOURCE_DATA_FAILURE.json').write_text(json.dumps({'checks':checks,'native_calls':0},indent=2)+'\n');raise AssertionError(n)
check('exact source pin',fingerprint(s)==m['source'])
check('exact full literal audit pin',fingerprint(a)==m['audit'])
check('same actual51 telescope',d['telescope']==da['telescope']==p['telescope']==pl['telescope']==m['actual_telescope'] and len(d['args'])==51)
check('same actual51 ordered arguments',d['args']==p['args']==m['actual_arguments'])
check('generic33 exact arguments',g['telescope']==m['generic_telescope'] and len(g['args'])==33 and g['args']==ga['args']==m['generic_arguments'])
check('generic literal telescope expands Matched',ga['telescope']==literal(g['telescope'])==m['generic_literal_telescope'])
check('generic full literal conclusion',ga['conclusion']==literal(g['conclusion'])==m['generic_literal_conclusion'])
check('whole source parent first conjunct',d['conclusion']=='('+p['conclusion']+') ∧\n    ('+m['new_witness_extension']+')')
check('whole literal parent first conjunct',da['conclusion']=='('+pl['conclusion']+') ∧\n    ('+m['new_literal_witness_extension']+')')
check('prior witness predicate retained byte-exact',m['parent_witness_extension']==pm['new_witness_extension'])
check('one appended guarded consequence',m['new_witness_extension']==pm['new_witness_extension']+' ∧\n        '+m['new_guarded_consequence'])
shifted=g['conclusion'].replace('i + 2','j + 3').replace('i + 1','j + 2');shifted=re.sub(r'\bi\b','(j + 1)',shifted)
check('exact generic shifted to same j+1',shifted==m['generic_instantiation_at_j_plus_one'] and m['new_guarded_consequence']=='(41 < j → base = 4 → U (j + 1) = 4 →\n    ('+shifted+'))')
check('full new literal predicate expansion',literal(m['new_witness_extension'])==m['new_literal_witness_extension'])
check('same eight conclusion guards',m['new_witness_extension'].split('∃ j base',1)[0]==pm['new_witness_extension'].split('∃ j base',1)[0] and m['new_witness_extension'].split('∃ j base',1)[0].count('→')==8)
check('base0 and earlier six ports retained','(base = 0 →' in m['new_witness_extension'] and 'P (j + 1) = 3 ∧ LowerMismatch' in m['new_witness_extension'])
check('large-exit current supports retained','base = 7 → 2 ≤ Q U L j ∧ Q U L j ≤ 6' in m['new_witness_extension'] and 'base = 8 → 10 ≤ Q U L j ∧ Q U L j ≤ 15' in m['new_witness_extension'])
check('new terminal lower possibility explicit','U (i + 1) = 14 ∧ P (i + 1) = 4 ∧ LowerMismatch A V (i + 1)' in g['conclusion'])
lower=g['conclusion'].split('(U (i + 1) = 14 ∧ P (i + 1) = 4',1)[1].split(' ∨',1)[0]
check('no interior width asserted in new lower port','i + 2 < V' not in lower)
check('interior width for exactly three matched ports',g['conclusion'].count('i + 2 < V')==3)
check('exact five existing helper copies',s[s.index('private theorem row_bit'):s.index('private theorem four_current_zero_profile')]==pm['copied_private_helpers']['whole_source_span'] and m['copied_private_helpers']==pm['copied_private_helpers'])
check('one current source import',re.findall(r'^import (.+)$',s,re.M)==['LowerLargeExitSupport'])
check('one current audit import',re.findall(r'^import (.+)$',a,re.M)==['LowerFourReturnSuccessor'])
body=s[d['proof']:s.index('\n#print axioms '+gn,d['proof'])]
check('complete same51 parent call','have previous := P196.Research.LowerLargeExitSupport.'+pn+' '+' '.join(d['args']) in body)
check('same existential selected once',body.count('obtain ⟨j,base,')==1 and body.count('previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37')==1)
check('whole previous proof retained','refine ⟨previous,?_⟩' in body)
check('whole witness fields retained','fourPorts,fourRoom,sevenSupport,eightSupport,?_⟩' in body)
check('same actual generic33 supplier call','same_four_zero_matched_five_successor A P U V W L (j + 1)' in body)
check('width derived internally','by have width := fourRoom long four; omega' in body)
check('matched five port selected from retained four rows','P (j + 1) = 9 ∧ Matched A V (j + 1) 5' in body and 'exact second.2' in body)
check('reflected T/R cuts selected from same long row','exact ⟨fourRow.2.2.1,fourRow.2.2.2.1⟩' in body)
gb=s[g['proof']:d['start']]
check('same matched ancestor phase supplier','same_matched_ancestor_phase_step A P V i 5 hA room hGrowA hAP' in gb)
check('same actual growing P emission','row_grow P W i hP (by omega) hGrowP' in gb and 'rw [hPU (i + 1) (by omega),pValue,pLow,nextPBack] at emitU' in gb)
check('actual P reflected cut zero proved','have nextPBack : carry P (W - (i + 1)) = 0' in gb)
check('existing matched-terminal room used exactly three times',gb.count('matched_terminal_room A V (i + 1)')==3)
check('new future-C premise absent','FutureNineFrame' not in g['telescope'] and 'nextColumns (nextColumns' not in g['telescope'] and 'hC' not in g['args'])
check('four scalar private interfaces',re.findall(r'^private theorem (four_current_zero_profile|zero_low_high_triple_values|nine_or_fourteen_zero_profile|nine_low_one_predecessor_pairs)\b',s,re.M)==['four_current_zero_profile','zero_low_high_triple_values','nine_or_fourteen_zero_profile','nine_low_one_predecessor_pairs'])
check('four scalar interfaces used in generic body',all(x in gb for x in ['four_current_zero_profile','zero_low_high_triple_values','nine_or_fourteen_zero_profile','nine_low_one_predecessor_pairs']))
check('all source axiom queries',re.findall(r'^#print axioms (.+)$',s,re.M)==[gn,an])
check('all literal audit axiom queries',re.findall(r'^#print axioms (.+)$',a,re.M)==['literal_'+gn,'literal_'+an])
check('complete generic literal application','using ('+gn+' '+' '.join(g['args'])+')' in a)
check('complete actual literal application','using ('+an+' '+' '.join(d['args'])+')' in a)
check('no proof admission',not re.search(r'\b(?:sorry|admit)\b',s+a) and not re.search(r'^\s*axiom\s',s+a,re.M))
for name,row in json.loads((P/'REFERENCE_BINDINGS.json').read_text())['files'].items():
 check('complete reference '+name,fingerprint((P/'reference'/name).read_text())=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
review=json.loads((P/'reference/PARENT_GENUINE_REVIEW.json').read_text());rb=json.loads((P/'reference/PARENT_GENUINE_READBACK.json').read_text())
check('genuine parent current identity',review['candidate']['commit']==scope['parent_candidate']==m['parent_candidate'] and review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED' and review['source_changes_requested']==[])
rr=next(x for x in rb['files'] if x['path']=='SOURCE_REVIEW.json')
check('genuine parent whole receipt pin',all(fingerprint((P/'reference/PARENT_GENUINE_REVIEW.json').read_text())[k]==rr[k] for k in ['bytes','sha256','git_blob_sha1']) and rb['source']['commit']==scope['parent_genuine_review'])
check('no historical native acceptance inferred',scope['native_calls']==m['native_calls']==0 and scope['ancestor_current_repair']==m['ancestor_current_repair'] and m['ancestor_current_repair_uncompiled'] is True)
check('no caller premise',m['additional_public_premises']==scope['new_public_premises']==[])
check('complete current lower history preserved',scope['lower_full_history_lower_bound_seconds']=='832.00232754599588' and scope['lower_comparable_native_seconds']=='564.53848449399588' and scope['historical_first_wrapper_overhead']=='UNKNOWN')
check('original153 remains separate',scope['original153_separate_ledger']['consumed_seconds']=='1177.128410577997596' and scope['original153_separate_ledger']['residual_seconds']=='22.871589422002404' and scope['original153_separate_ledger']['new_charge_seconds']=='0')
records=[]
def row(family,inputs,guard,conclusion):
 item={'family':family,'inputs':inputs,'hypotheses':bool(guard),'conclusion':bool(conclusion),'pass':not guard or bool(conclusion)}
 records.append(item)
 if not item['pass']:raise AssertionError(item)
for e,f,gc in itertools.product(range(2),repeat=3):
 t=4+(4+e)%10;r=t%10+(t+f)%10;q=r%10+(r+gc)%10
 row('four_current_zero_profile',[t,r,q,e,f,gc],(t+f)//10==1 and (r+gc)//10==1,(t,r,q,e,f,gc)==(9,9,9,1,1,1))
for u,e,f,gc in itertools.product(range(19),range(2),range(2),range(2)):
 t=u%10+(u+e)%10;r=t%10+(t+f)%10
 row('zero_low_high_triple_values',[u,t,r,e,f,gc],(u+e)//10==1 and (t+f)//10==1 and (r+gc)//10==1,u in [9,14,17,18])
for u,e,f,gc in itertools.product([9,14],range(2),range(2),range(2)):
 t=u%10+(u+e)%10;r=t%10+(t+f)%10;q=r%10+(r+gc)%10
 row('nine_or_fourteen_zero_profile',[u,t,r,q,e,f,gc],(u+e)//10==1 and (t+f)//10==1 and (r+gc)//10==1,(t,r,q,e,f,gc)==(9,9,9,1,1,1))
pairs=[]
for pp in range(4,10):
 u=(pp+1)%10+9;guard=u in [9,14,17,18]
 row('nine_low_one_predecessor_pairs',[u,pp],guard,(u,pp) in [(9,9),(14,4),(17,7),(18,8)])
 if guard:pairs.append([u,pp])
check('all182 new scalar records pass',len(records)==182 and all(x['pass'] for x in records))
check('all four exact pairs realized',sorted(pairs)==sorted(scope['new_successor_pairs']))
check('no global claim',scope['global_pool_admission'] is False and scope['branch_closure'] is False and scope['P196']=='UNDECIDED')
(P/'CURRENT_SCALAR_DATA.json').write_text(json.dumps({'schema':1,'status':'PASS_NEW_SCALAR_ARITHMETIC_SCREEN_ONLY','records':records,'passed':len(records),'failed':0,'screen_runs':1,'native_calls':0,'qualification':'Current arithmetic screening; not Lean acceptance or a witness-existence claim.'},indent=2)+'\n')
report={'schema':1,'status':'PASS_CURRENT_SOURCE_BINDINGS_UNCOMPILED','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'old_suites_rerun':0,'current_scalar_rows':len(records),'qualification':'Current source/interface/provenance DATA only; no Lean proof acceptance.'}
(P/'CURRENT_SOURCE_DATA.json').write_text(json.dumps(report,indent=2)+'\n')
files={str(x.relative_to(P)):x.read_text() for x in sorted(P.rglob('*')) if x.is_file() and '__pycache__' not in x.parts}
rows=[{'path':n,**fingerprint(b)} for n,b in files.items()]
if P!=R:(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'scalar_rows':len(records),'files':len(rows),'source':m['source'],'audit':m['audit'],'native_calls':0}))
