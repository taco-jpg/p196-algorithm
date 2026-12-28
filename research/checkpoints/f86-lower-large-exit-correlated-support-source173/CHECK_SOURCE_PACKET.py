from pathlib import Path
import json,re
from SOURCE_ASSEMBLY_UTILS import declaration,literal,fingerprint
R=Path(__file__).resolve().parent;P=R if (R/'SOURCE_CONSTRUCTION.json').exists() else R/'packet'
s=(P/'LowerLargeExitSupport.lean').read_text();a=(P/'LowerLargeExitSupportAudit.lean').read_text()
m=json.loads((P/'SOURCE_CONSTRUCTION.json').read_text());scope=json.loads((P/'SCOPE_AND_PROVENANCE.json').read_text())
ps=(P/'reference/PARENT_SOURCE.lean').read_text();pa=(P/'reference/PARENT_LITERAL_AUDIT.lean').read_text();pm=json.loads((P/'reference/PARENT_SOURCE_CONSTRUCTION.json').read_text())
gn='same_large_predecessor_double_zero_impossible';an='same_u26_nine_one_fourteen_lower_large_exit_support';pn='same_u26_nine_one_fourteen_lower_four_exit_interior'
g=declaration(s,gn);d=declaration(s,an);ga=declaration(a,'literal_'+gn);da=declaration(a,'literal_'+an);p=declaration(ps,pn);pl=declaration(pa,'literal_'+pn)
checks=[]
def check(n,ok,observed=None):
 checks.append({'name':n,'pass':bool(ok),'observed':observed})
 if not ok:
  (P/'CURRENT_SOURCE_DATA_FAILURE.json').write_text(json.dumps({'checks':checks,'native_calls':0},indent=2)+'\n');raise AssertionError(n)
check('exact source pin',fingerprint(s)==m['source'] and m['source']['sha256']=='baf0763675afba19a587fe2a52081908d7de57cf0f4689610b036a898fe8caed')
check('exact full audit pin',fingerprint(a)==m['audit'] and m['audit']['sha256']=='32fd63939b2dd586455466ff8e57e5b17a708c7fa1a46774d83bcaf930a0332e')
check('same actual51 telescope',d['telescope']==da['telescope']==p['telescope']==pl['telescope']==m['actual_telescope'] and len(d['args'])==51)
check('same actual51 ordered arguments',d['args']==p['args']==m['actual_arguments'])
check('generic17 complete telescope',g['telescope']==ga['telescope']==m['generic_telescope'] and len(g['args'])==17)
check('generic exact contradiction type',g['conclusion']==ga['conclusion']=='False')
check('whole source parent first conjunct',d['conclusion']=='('+p['conclusion']+') ∧\n    ('+m['new_witness_extension']+')')
check('whole literal parent first conjunct',da['conclusion']=='('+pl['conclusion']+') ∧\n    ('+m['new_literal_witness_extension']+')')
check('prior witness predicate retained byte-exact',m['parent_witness_extension']==pm['new_witness_extension'])
check('exact two added guards',m['new_witness_extension']==pm['new_witness_extension']+' ∧\n        (41 < j → base = 7 → 2 ≤ Q U L j ∧ Q U L j ≤ 6) ∧\n        (41 < j → base = 8 → 10 ≤ Q U L j ∧ Q U L j ≤ 15)')
check('full new literal predicate expansion',literal(m['new_witness_extension'])==m['new_literal_witness_extension'])
check('same eight conclusion guards',m['new_witness_extension'].split('∃ j base',1)[0]==pm['new_witness_extension'].split('∃ j base',1)[0] and m['new_witness_extension'].split('∃ j base',1)[0].count('→')==8)
check('base0 and interior lower port retained','(base = 0 →' in m['new_witness_extension'] and 'LowerMismatch A V (j + 1)' in m['new_witness_extension'])
check('prior base4 terminal room retained','(41 < j → base = 4 → j + 2 < V ∧ j + 4 < L)' in m['new_witness_extension'])
check('exact five existing helper copies',s[s.index('private theorem row_bit'):g['start']]==pm['copied_private_helpers']['whole_source_span'] and m['copied_private_helpers']==pm['copied_private_helpers'])
check('one current source import',re.findall(r'^import (.+)$',s,re.M)==['LowerFourExitInterior'])
check('one current audit import',re.findall(r'^import (.+)$',a,re.M)==['LowerLargeExitSupport'])
body=s[d['proof']:s.index('\n#print axioms '+gn,d['proof'])]
check('complete same51 parent call','have previous := P196.Research.LowerFourExitInterior.'+pn+' '+' '.join(d['args']) in body)
check('same existential selected once',body.count('obtain ⟨j,base,')==1 and body.count('previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37')==1)
check('whole previous proof retained','refine ⟨previous,?_⟩' in body)
check('same parent fields and terminal room returned','fourPorts,fourRoom,?_,?_⟩' in body)
check('only two generic calls',body.count('same_large_predecessor_double_zero_impossible P U W L j')==2)
check('same actual17 call ports',body.count('hP hU hT hLW (by omega) hGrowP hPU hcU (by omega) nextUl eZero fZero')==2)
check('exact inherited seven exclusion reused','have notSeven := sevenQ long seven' in body)
check('actual current reflected bits bounded',body.count('row_bit U L (L - (j + 1)) hU')==2 and body.count('row_bit (T U L) L (L - (j + 1)) hT')==2 and body.count('row_bit (R U L) L (L - (j + 1)) hR')==2)
gb=s[g['proof']:d['start']]
for n,fragment in [('current predecessor lower bound','(pLarge : 15 ≤ P i)'),('next lowU0','(uLow : carry U (i + 1) = 0)'),('next reflectedU0','(uHigh : carry U (L - (i + 1)) = 0)'),('next reflectedT0','(tHigh : carry (T U L) (L - (i + 1)) = 0)')]:check(n,fragment in g['telescope'])
check('actual growing predecessor emission','row_grow P W i hP room hGrowP' in gb and 'rw [hPU (i + 1) (by omega)] at emitU' in gb)
check('delayed residue at least5','have delayedLower : 5 ≤ (P i + carry P (W - (i + 1))) % 10' in gb)
check('actual nextU lower and T bound','have nextLower : 5 ≤ U (i + 1)' in gb and 'have nextTLarge : 10 ≤ T U L (i + 1)' in gb)
check('explicit two residue normalizations','rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt uSumSmall] at emitT' in gb)
check('actual reflected T contradiction','row_high (T U L) L (i + 1) hT' in gb and 'Nat.reduceAdd,tHigh] at tHighEquation' in gb)
check('generic has no ancestor match hypothesis','Matched' not in g['telescope'] and 'Admissible V A' not in g['telescope'])
check('all source axiom queries',re.findall(r'^#print axioms (.+)$',s,re.M)==[gn,an])
check('all literal audit axiom queries',re.findall(r'^#print axioms (.+)$',a,re.M)==['literal_'+gn,'literal_'+an])
check('complete generic literal application','exact '+gn+' '+' '.join(g['args']) in a)
check('complete actual literal application','using ('+an+' '+' '.join(d['args'])+')' in a)
check('no proof admission',not re.search(r'\b(?:sorry|admit)\b',s+a) and not re.search(r'^\s*axiom\s',s+a,re.M))
for name,row in json.loads((P/'REFERENCE_BINDINGS.json').read_text())['files'].items():check('complete reference '+name,fingerprint((P/'reference'/name).read_text())=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
check('checked FirstExit is only reused',m['checked_first_exit_reuse']['object_sha256']=='1e7f8cfea5f71de830edcc2e9a101b7aefb46820cba5f476a537ee85cb99bcd7' and m['checked_first_exit_reuse']['repeat_stages']==0 and 'LowerFirstExitCarryPorts' not in m['required_new_compilation_order'])
check('source-only pending parent review',scope['status']==m['status']=='SOURCE_ONLY_UNCOMPILED' and m['parent_genuine_review_pending'] is True and m['native_calls']==scope['native_calls']==0)
check('no caller premise',m['additional_public_premises']==scope['new_public_premises']==[])
check('complete current lower history preserved',scope['lower_full_history_lower_bound_seconds']=='670.06375538599588' and scope['lower_comparable_native_seconds']=='450.45655887499588' and scope['historical_first_wrapper_overhead']=='UNKNOWN')
check('original153 remains separate',scope['original153_separate_ledger']['consumed_seconds']=='1177.128410577997596' and scope['original153_separate_ledger']['residual_seconds']=='22.871589422002404' and scope['original153_separate_ledger']['new_charge_seconds']=='0')
check('no global claim',scope['global_pool_admission'] is False and scope['branch_closure'] is False and scope['P196']=='UNDECIDED')
report={'schema':1,'status':'PASS_CURRENT_SOURCE_BINDINGS_UNCOMPILED','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'old_suites_rerun':0,'finite_screening_runs':0,'qualification':'Static current source/interface/provenance checks; no Lean proof acceptance inferred.'}
(P/'CURRENT_SOURCE_DATA.json').write_text(json.dumps(report,indent=2)+'\n')
files={str(x.relative_to(P)):x.read_text() for x in sorted(P.rglob('*')) if x.is_file() and '__pycache__' not in x.parts}
rows=[{'path':n,**fingerprint(b)} for n,b in files.items()]
if P!=R:(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'files':len(rows),'source':m['source'],'audit':m['audit'],'native_calls':0}))
