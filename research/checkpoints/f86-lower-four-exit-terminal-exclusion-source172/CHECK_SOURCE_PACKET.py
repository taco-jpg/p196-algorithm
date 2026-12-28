from pathlib import Path
import hashlib,json,re,sys
from SOURCE_ASSEMBLY_UTILS import declaration,literal,fingerprint

R=Path(__file__).resolve().parent
P=R if (R/'SOURCE_CONSTRUCTION.json').exists() else R/'packet'
source=(P/'LowerFourExitInterior.lean').read_text()
audit=(P/'LowerFourExitInteriorAudit.lean').read_text()
meta=json.loads((P/'SOURCE_CONSTRUCTION.json').read_text())
scope=json.loads((P/'SCOPE_AND_PROVENANCE.json').read_text())
parent=(P/'reference/PARENT_SOURCE.lean').read_text()
parent_audit=(P/'reference/PARENT_LITERAL_AUDIT.lean').read_text()
old_meta=json.loads((P/'reference/PARENT_SOURCE_CONSTRUCTION.json').read_text())
GENERIC='same_terminal_lower_eight_impossible'
ACTUAL='same_u26_nine_one_fourteen_lower_four_exit_interior'
PARENT='same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter'
g=declaration(source,GENERIC);a=declaration(source,ACTUAL)
ga=declaration(audit,'literal_'+GENERIC);aa=declaration(audit,'literal_'+ACTUAL)
p=declaration(parent,PARENT);pa=declaration(parent_audit,'literal_'+PARENT)
checks=[]
def check(name,ok,observed=None):
 checks.append({'name':name,'pass':bool(ok),'observed':observed})
 if not ok:
  (P/'CURRENT_SOURCE_DATA_FAILURE.json').write_text(json.dumps({'schema':1,'checks':checks,'native_calls':0},indent=2)+'\n')
  raise AssertionError(name)

check('exact selected source',fingerprint(source)==meta['source'] and meta['source']['sha256']=='d1496b90e4d37da31e6f443aaa429cf75b5df657d43da66f55c43e1e692162d1')
check('exact selected full audit',fingerprint(audit)==meta['audit'] and meta['audit']['sha256']=='8fe1bf7b6e5093b5df619037fc8caf2b9701f262f01b93fabae873c2945da51a')
check('actual51 telescope unchanged',a['telescope']==p['telescope']==pa['telescope']==aa['telescope']==meta['public_telescope'] and len(a['args'])==51)
check('actual51 exact argument order',a['args']==p['args']==meta['public_arguments'])
check('generic26 full telescope',len(g['args'])==26 and g['telescope']==ga['telescope']==meta['generic_interfaces'][GENERIC]['telescope'])
check('generic contradiction full type',g['conclusion']==ga['conclusion']=='False')
check('whole source parent first conjunct',a['conclusion']=='('+p['conclusion']+') ∧\n    ('+meta['new_witness_extension']+')')
check('whole expanded audit parent first conjunct',aa['conclusion']=='('+pa['conclusion']+') ∧\n    ('+meta['new_literal_witness_extension']+')')
check('prior source conclusion exact',meta['parent_source_conclusion']==p['conclusion'])
check('prior literal conclusion exact',meta['parent_literal_conclusion']==pa['conclusion'])
check('one appended guarded consequence',meta['new_witness_extension']==old_meta['new_witness_extension']+' ∧\n        (41 < j → base = 4 → j + 2 < V ∧ j + 4 < L)')
check('retained exact existential prefix',meta['prior_witness_extension']==old_meta['new_witness_extension'])
check('complete new predicate expansion',literal(meta['new_witness_extension'])==meta['new_literal_witness_extension'])
guard_prefix=meta['new_witness_extension'].split('∃ j base',1)[0]
check('exact eight conclusion guards',guard_prefix==old_meta['new_witness_extension'].split('∃ j base',1)[0] and guard_prefix.count('→')==8)
check('same witness bound and base0 branch retained','∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8' in meta['new_witness_extension'] and '(base = 0 →' in meta['new_witness_extension'])
check('five exact private helper copies',source[source.index('private theorem row_bit'):g['start']]==old_meta['copied_private_helpers']['whole_source_span'] and meta['copied_private_helpers']==old_meta['copied_private_helpers'])
check('private copy identities',meta['copied_private_helpers']['names']==['row_bit','row_low','row_high','row_ng','row_grow'] and fingerprint(meta['copied_private_helpers']['whole_source_span'])==meta['copied_private_helpers']['binding'])
check('current parent import',re.findall(r'^import (.+)$',source,re.M)==['LowerLongExitAncestorFilter'])
check('current audit import',re.findall(r'^import (.+)$',audit,re.M)==['LowerFourExitInterior'])
actual_body=source[a['proof']:source.index('\n#print axioms '+GENERIC,a['proof'])]
check('complete same51 parent application','have previous := P196.Research.LowerLongExitAncestorFilter.'+PARENT+' '+' '.join(a['args']) in actual_body)
check('whole parent proof returned before extension','refine ⟨previous,?_⟩' in actual_body)
check('same existing existential selected once',actual_body.count('previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37')==1 and actual_body.count('obtain ⟨j,base,')==1)
check('all original existential fields retained','refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,\n    carries,zeroCase,longResult,shortCases,sixShort,remainingBases,sevenQ,eightPorts,fourPorts,?_⟩' in actual_body)
check('five existing matched room applications',len(re.findall(r'matched_terminal_room A V \(j \+ 1\)',actual_body))==5 and re.findall(r'matched_terminal_room A V \(j \+ 1\) (\d+)',actual_body)==['0','5','7','8','9'])
check('sixth lower port retained', 'obtain ⟨uEight,pThree,_lower,_back,pLow⟩ := sixth' in actual_body)
check('only terminality contradicted','by_cases terminal : j + 2 = V' in actual_body and 'same_terminal_lower_eight_impossible P U W L (j + 1)' in actual_body)
check('actual26 generic argument mapping', 'hP hU hT hR hB (by omega) (by omega) hGrowP hPU hcU hcT hcR hcQ hcB\n          pHead pThree (by simpa only [Nat.add_assoc,Nat.reduceAdd] using pLow)\n          uEight ul tl rl' in actual_body)
check('head10 internally derived','next_column_overflow_outer A V hA.1 hGrowA' in actual_body and 'rw [hAP 0 (by omega),hA0,aLowOne] at equation' in actual_body)
generic_body=source[g['proof']:a['start']]
for name,value in [('pLowOne','carry P 1 = 1'),('pOne','P 1 = 3'),('uHead','U 0 = 1'),('uOne','U 1 = 4'),('tHead','T U L 0 = 2'),('tOne','T U L 1 = 8'),('tAt','T U L i = 16'),('rHead','R U L 0 = 4'),('rOne','R U L 1 = 17'),('rAt','R U L i = 12'),('qHead','Q U L 0 = 9'),('bHead','nextColumns (Q U L) L 0 = 10')]:
 check('explicit actual column identity '+name,'have '+name+' : '+value+' := by' in generic_body)
check('terminal width pair exact','(widthP : W = i + 2) (widthU : L = i + 3)' in g['telescope'])
check('low UTR000 premises exact',all(x in g['telescope'] for x in ['(uLow : carry U i = 0)','(tLow : carry (T U L) i = 0)','(rLow : carry (R U L) i = 0)']))
check('actual nongrowing B contradiction','row_high (nextColumns (Q U L) L) (L + 1) 0 hB' in generic_body and 'rw [hcB,bHead] at bFinal' in generic_body)
check('no ancestor premise added to generic','Admissible V A' not in g['telescope'] and 'Matched' not in g['telescope'])
check('all source axiom queries',re.findall(r'^#print axioms (.+)$',source,re.M)==[GENERIC,ACTUAL])
check('all full audit axiom queries',re.findall(r'^#print axioms (.+)$',audit,re.M)==['literal_'+GENERIC,'literal_'+ACTUAL])
check('audit full26 call','exact '+GENERIC+' '+' '.join(g['args']) in audit)
check('audit full51 call','using ('+ACTUAL+' '+' '.join(a['args'])+')' in audit)
check('no proof admissions',not re.search(r'\b(?:sorry|admit)\b',source+audit) and not re.search(r'^\s*axiom\s',source+audit,re.M))
review=json.loads((P/'reference/PARENT_GENUINE_REVIEW.json').read_text())
check('genuine parent remains source only',review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED' and review['compiled'] is False and review['same_selected_j_base_run'] is True and review['source_changes_requested']==[])
for name,row in json.loads((P/'REFERENCE_BINDINGS.json').read_text())['files'].items():
 check('whole reference '+name,fingerprint((P/'reference'/name).read_text())=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
check('carrier is reused without rerun',meta['checked_carrier_reuse']['sha256']=='6df006d3de5f7a5eec45f509becdb69ce531e0dddff959c0d9ca40cd604b595b' and meta['checked_carrier_reuse']['repeat_compile_replay_audit'] is False and 'ExistingNeutralBandRunSupplier' not in meta['required_new_compilation_order'])
check('source status uncompiled',scope['status']==meta['status']=='SOURCE_ONLY_UNCOMPILED' and scope['native_calls']==meta['native_executions']==0)
check('no added public premise',scope['new_public_premises']==meta['additional_public_premises']==[])
check('all prior lower costs retained',scope['lower_full_history_lower_bound_seconds']=='539.00140347399588' and scope['lower_comparable_native_seconds']=='344.15344160399588' and scope['historical_first_wrapper_overhead']=='UNKNOWN')
check('separate original153 unchanged',scope['original153_separate_ledger']['consumed_seconds']=='1177.128410577997596' and scope['original153_separate_ledger']['residual_seconds']=='22.871589422002404' and scope['original153_separate_ledger']['new_charge_seconds']=='0')
check('no global closure or admission',scope['global_pool_admission'] is False and scope['branch_closure'] is False and scope['P196']=='UNDECIDED')
report={'schema':1,'status':'PASS_CURRENT_SOURCE_BINDINGS_UNCOMPILED','checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'finite_screening_runs':0,'historical_suites_rerun':0,'qualification':'Current source/interface/provenance checks only; no Lean acceptance or generic proof validation is inferred.'}
(P/'CURRENT_SOURCE_DATA.json').write_text(json.dumps(report,indent=2)+'\n')
files={str(p.relative_to(P)):p.read_text() for p in sorted(P.rglob('*')) if p.is_file() and p.suffix!='.pyc' and '__pycache__' not in p.parts}
rows=[{'path':n,**fingerprint(b)} for n,b in files.items()]
if P!=R:(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'files':len(rows),'source':meta['source'],'audit':meta['audit'],'native_calls':0}))
