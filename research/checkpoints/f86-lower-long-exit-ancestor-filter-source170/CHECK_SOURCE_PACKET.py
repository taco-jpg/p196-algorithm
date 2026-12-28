from pathlib import Path
import hashlib,json,re
HERE=Path(__file__).resolve().parent
ROOT=HERE if (HERE/'LowerLongExitAncestorFilter.lean').is_file() else HERE/'packet'
def pin(text):
 b=text.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def header(text,name):
 start=text.index('theorem '+name+'\n')+len('theorem '+name);depth=0
 for i in range(start,len(text)):
  if text[i] in '([{':depth+=1
  elif text[i] in ')]}':depth-=1
  elif text[i]==':' and depth==0:
   end=text.index(' := by',i);return text[start:i],text[i+1:end].strip()
 raise ValueError(name)
records=[]
def check(name,condition):records.append({'name':name,'pass':bool(condition)})
source=(ROOT/'LowerLongExitAncestorFilter.lean').read_text()
audit=(ROOT/'LowerLongExitAncestorFilterAudit.lean').read_text()
meta=json.loads((ROOT/'SOURCE_CONSTRUCTION.json').read_text())
scope=json.loads((ROOT/'SCOPE_AND_PROVENANCE.json').read_text())
bindings=json.loads((ROOT/'SOURCE_INPUT_BINDINGS.json').read_text())['bindings']
parent=(ROOT/'reference/PARENT_SOURCE.lean').read_text()
parent_audit=(ROOT/'reference/PARENT_LITERAL_AUDIT.lean').read_text()
parent_meta=json.loads((ROOT/'reference/PARENT_SOURCE_CONSTRUCTION.json').read_text())
name='same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter'
parent_name='same_u26_nine_one_fourteen_lower_long_exit_carry_ports'
tel,con=header(source,name);atel,acon=header(audit,'literal_'+name)
ptel,pcon=header(parent,parent_name);patel,pacon=header(parent_audit,'literal_'+parent_name)
check('source fingerprint exact',pin(source)==meta['source'])
check('audit fingerprint exact',pin(audit)==meta['audit'])
check('source actual51 telescope retained',tel==ptel==meta['public_telescope'])
check('literal actual51 telescope retained',atel==patel==ptel)
check('actual51 ordered arguments retained',meta['public_arguments']==parent_meta['public_arguments'] and len(meta['public_arguments'])==51)
check('complete source parent retained',con=='('+pcon+') ∧\n    ('+meta['new_witness_extension']+')')
check('complete expanded literal parent retained',acon=='('+pacon+') ∧\n    ('+meta['new_literal_witness_extension']+')')
check('same complete prior witness extension',meta['prior_witness_extension']==parent_meta['new_witness_extension'])
check('prior witness is exact prefix',meta['new_witness_extension'].startswith(meta['prior_witness_extension']+' ∧\n'))
check('no added caller premise',meta['additional_public_premises']==scope['additional_public_premises']==[])
check('eight returned guards retained',meta['public_guard_count_unchanged']==8 and scope['eight_returned_guards_retained'] is True)
check('same witness selected once',source.count('previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37')==1)
check('whole parent application has51 ordered arguments',parent_name+' '+' '.join(meta['public_arguments']) in source)
check('actual literal application has51 ordered arguments',name+' '+' '.join(meta['public_arguments']) in audit)
check('zero and short cases retained', 'carries,zeroCase,longResult,shortCases,sixShort,remainingBases,sevenQ' in source)
check('source imports immediate parent only',re.findall(r'^import (.+)$',source,re.M)==['LowerLongExitCarryPorts'])
check('audit imports current module only',re.findall(r'^import (.+)$',audit,re.M)==['LowerLongExitAncestorFilter'])
copy=meta['copied_private_helpers']['whole_source_span']
check('five copied helper names',meta['copied_private_helpers']['names']==['row_bit','row_low','row_high','row_ng','row_grow'])
check('copied helper source exact parent',copy==parent[parent.index('private theorem row_bit'):parent.index('/- This adapter only instantiates')])
check('copied helper source exact current',copy==source[source.index('private theorem row_bit'):source.index('private theorem high_triple_scalar')])
check('copied helper bytes unchanged',pin(copy)==meta['copied_private_helpers']['binding'] and meta['copied_private_helpers']['changed_bytes']==0)
names=list(meta['generic_interfaces'])
check('three generic arities', [len(meta['generic_interfaces'][n]['arguments']) for n in names]==[31,30,32])
for n,d in meta['generic_interfaces'].items():
 gt,gc=header(source,n);lt,lc=header(audit,'literal_'+n)
 check(n+' source interface complete',gt==d['telescope'] and gc==d['conclusion'])
 check(n+' expanded literal interface complete',lt==d['literal_telescope'] and lc==d['literal_conclusion'])
 check(n+' complete literal application',n+' '+' '.join(d['arguments']) in audit)
 check(n+' no unexpanded literal phase predicate',not re.search(r'\b(?:Matched|LowerMismatch|UpperMismatch)\b',lt+lc))
check('base6 location is returned implication','(base = 6 → j ≤ 41)' in meta['new_witness_extension'])
check('long remaining4/7/8 exact','(41 < j → base = 4 ∨ base = 7 ∨ base = 8)' in meta['new_witness_extension'])
check('base7 q7 exclusion conditional','(41 < j → base = 7 → Q U L j ≠ 7)' in meta['new_witness_extension'])
check('base8 q15 condition retained','(41 < j → base = 8 → Q U L j = 15 → ' in meta['new_witness_extension'])
check('base4 long condition retained','(41 < j → base = 4 → ' in meta['new_witness_extension'])
check('same actual ancestor public supplier used',source.count('same_matched_ancestor_phase_step A P V i')==3)
check('existing matched-terminal supplier reused',source.count('matched_terminal_room A V (i + 1)')==2)
check('six exact U/P successor pairs',all(x in meta['generic_interfaces'][names[2]]['conclusion'] for x in [
 'U (i + 1) = 9 ∧ P (i + 1) = 4','U (i + 1) = 4 ∧ P (i + 1) = 9',
 'U (i + 1) = 7 ∧ P (i + 1) = 11','U (i + 1) = 8 ∧ P (i + 1) = 12',
 'U (i + 1) = 9 ∧ P (i + 1) = 13','U (i + 1) = 8 ∧ P (i + 1) = 3']))
check('terminal lower mismatch preserved','LowerMismatch A V (i + 1)' in meta['generic_interfaces'][names[2]]['conclusion'] and 'i + 2 < V' not in meta['generic_interfaces'][names[2]]['conclusion'])
check('all source axiom queries',re.findall(r'^#print axioms (.+)$',source,re.M)==names+[name])
check('all literal axiom queries',re.findall(r'^#print axioms (.+)$',audit,re.M)==['literal_'+n for n in names+[name]])
check('whole actual literal has no unresolved phase predicates',not re.search(r'\b(?:Matched|LowerMismatch|UpperMismatch)\b',acon))
check('no proof admission or guessed private ID',not re.search(r'\b(?:sorry|admit|axiom)\b',source+audit) and '_private.' not in source+audit)
phase=(ROOT/'reference/ActualAncestorPhaseClosure.lean').read_text()
ports=(ROOT/'reference/NineMatchedAncestorPorts.lean').read_text()
check('public Matched definition exact','A i = base + 9 * carry A (V - i) ∧\n  carry A (i + 1) = carry A (V - i)' in ports)
check('public lower mismatch definition exact','A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0' in phase)
check('public upper mismatch definition exact','A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1' in phase)
review=json.loads((ROOT/'reference/PARENT_GENUINE_SOURCE_REVIEW.json').read_text())
check('genuine parent review source-only',review['candidate']==scope['parent_source'] and review['compiled'] is False and review['source_changes_requested']==0)
check('current remains source-only',scope['status']=='SOURCE_ONLY_UNCOMPILED' and scope['new_object'] is None and scope['new_native_authority'] is None)
check('no native screening or old suites',scope['native_calls']==scope['computational_screening_runs']==scope['historical_suites_rerun']==0)
check('lower full history retained',scope['lower_full_history_lower_bound_seconds']=='447.78576110099588')
check('lower comparable history retained',scope['lower_comparable_native_seconds']=='295.73671175799588')
check('original153 total retained',scope['original153_separate_ledger']['consumed_seconds']=='1177.128410577997596')
check('original153 residual retained',scope['original153_separate_ledger']['residual_seconds']=='22.871589422002404')
check('no closure or admission',scope['branch_closure'] is False and scope['global_pool_admission'] is False and scope['P196']=='UNDECIDED')
for file,expected in bindings.items():
 actual=pin((ROOT/'reference'/file).read_text())
 check('exact saved reference '+file,actual=={k:expected[k] for k in actual})
recipe=json.loads((ROOT/'DATA_INPUT_RECIPE.json').read_text())
check('all recipe inputs present',all((ROOT/p).is_file() for p in recipe['ordered_texts']))
report={'schema':1,'status':'PASS_SOURCE_DATA' if all(x['pass'] for x in records) else 'FAIL_SOURCE_DATA','checks':len(records),'failed':sum(not x['pass'] for x in records),'records':records,
 'proof_or_native_execution':False,'historical_suites_rerun':False,'qualification':'Current static source bindings only; no Lean acceptance or finite screening.'}
(ROOT/'SOURCE_DATA.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','checks','failed']}))
if report['failed']:
 print(json.dumps([x for x in records if not x['pass']]))
 raise SystemExit(1)
