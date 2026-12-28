from pathlib import Path
import hashlib,json,re,shutil
R=Path(__file__).resolve().parent;P=R/'packet'
OLD=Path('/workspace/scratch/uniform-lower-long-exit-ancestor-filter-0001/packet')
FAIL=Path('/workspace/scratch/uniform-lower-ancestor-filter-first-failure174')
REVIEW=Path('/workspace/scratch/cap-lower-long-exit-ancestor-filter-independent-review-0001')
def pin_bytes(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def pin(path):return pin_bytes(Path(path).read_bytes())
def put(name,d):
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2)+'\n')
def transfer(path,name):
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,p);assert p.read_bytes()==Path(path).read_bytes()
old=(OLD/'LowerLongExitAncestorFilter.lean').read_text();audit=(OLD/'LowerLongExitAncestorFilterAudit.lean').read_text()
text=old;operations=[]
def replace(a,b,label):
 global text
 assert text.count(a)==1,label
 text=text.replace(a,b,1);operations.append({'label':label,'old':a,'new':b,'count':1})
high=(R/'HIGH_TRIPLE_REPAIR.lean.txt').read_text();helpers=(R/'NEW_SCALAR_HELPERS.lean.txt').read_text()
replace('    (rh : 1 = (r + g) / 10) : 17 ≤ u := by\n  omega\n',
 '    (rh : 1 = (r + g) / 10) : 17 ≤ u := by\n'+high,'normalize the existing high-triple proof with exact low/high residue cases')
replace('private theorem same_high_triple_next_lower\n',helpers+'private theorem same_high_triple_next_lower\n','insert three private scalar interfaces without public assumptions')
replace('  have nextSmall : U (i + 1) ≤ 16 := by omega',
'''  have nextSmall : U (i + 1) ≤ 16 :=
    matched_high_next_upper_scalar base (P (i + 1))
      (carry P (W - (i + 1))) (carry P (W - (i + 2))) (U (i + 1))
      baseBound pBound pBackBit pAfterBit pHighEquation emitU''','replace the bounded next-U ambient omega with its exact scalar application')
replace('  have nextValues : U (i + 1) = 4 ∨ U (i + 1) = 7 ∨ U (i + 1) = 8 ∨ U (i + 1) = 9 := by\n    omega',
'''  have nextValues : U (i + 1) = 4 ∨ U (i + 1) = 7 ∨ U (i + 1) = 8 ∨ U (i + 1) = 9 :=
    four_next_values_scalar (U (i + 1)) (T U L (i + 1)) (R U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2)))
      (carry (R U L) (L - (i + 2))) eb fb gb uHigh emitT tHigh emitR rHigh''','isolate the complete four-value triple classification')
replace('      (U (i + 1) = 8 ∧ P (i + 1) = 3) := by omega',
'''      (U (i + 1) = 8 ∧ P (i + 1) = 3) :=
    four_predecessor_pairs_scalar (P (i + 1)) (carry P (W - (i + 1)))
      (carry P (W - (i + 2))) (U (i + 1))
      pBounds.1 pBounds.2 pBackBit pAfterBit pHighEquation emitU nextValues''','replace the rejected generated Omega disjunction term with a narrow scalar application')
inverse=text
for op in reversed(operations):
 assert inverse.count(op['new'])==1,op['label']
 inverse=inverse.replace(op['new'],op['old'],1)
assert inverse==old
P.mkdir(parents=True,exist_ok=True)
(P/'LowerLongExitAncestorFilter.lean').write_text(text)
transfer(OLD/'LowerLongExitAncestorFilterAudit.lean','LowerLongExitAncestorFilterAudit.lean')
def declarations(s):
 matches=list(re.finditer(r'(?m)^(private )?theorem ([A-Za-z0-9_]+)',s));out={}
 for index,m in enumerate(matches):
  end=matches[index+1].start() if index+1<len(matches) else s.index('\n#print axioms ',m.start())
  body=s[m.start():end];sep=body.index(':=')
  out[m.group(2)]={'private':m.group(1) is not None,'header':body[:sep],'body':body[sep:],'whole':body}
 return out
before=declarations(old);after=declarations(text)
new_names=set(after)-set(before)
assert new_names=={'matched_high_next_upper_scalar','four_next_values_scalar','four_predecessor_pairs_scalar'}
assert all(x in after and before[x]['header']==after[x]['header'] for x in before)
public={n:d for n,d in before.items() if not d['private']}
assert len(public)==4
assert before['same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter']==after['same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter']
assert before['same_eight_lower_high_exit_next_ports']==after['same_eight_lower_high_exit_next_ports']
put('EXACT_SOURCE_CORRECTION.json',{'schema':1,'baseline_candidate':'a09232d5f98a9f3ec971481a1be2bdb08615abf1','baseline_readback':'cba2ece5ef554346bfdfbadf1449ccb343e09447',
 'baseline_source':pin(OLD/'LowerLongExitAncestorFilter.lean'),'current_source':pin(P/'LowerLongExitAncestorFilter.lean'),'operations':operations,'whole_inverse_exact':True,
 'all11_existing_declaration_headers_exact':True,'new_private_helpers':sorted(new_names),'all4_public_headers_exact':True,'complete_actual51_proof_unchanged':True,
 'complete_literal_audit_unchanged':True,'correction_is_proof_terms_only':True,'source_compiled':False,'native_calls':0})
put('PUBLIC_INTERFACE_BINDINGS.json',{'schema':1,'public_types':{n:d['header'] for n,d in public.items()},'public_arities':[31,30,32,51],'actual51_proof':before['same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter']['body'],
 'literal_audit':pin(P/'LowerLongExitAncestorFilterAudit.lean'),'all_existing_headers':{n:d['header'] for n,d in before.items()},'same_selected_j_base_run':True,'eight_existing_guards_retained':True,'additional_public_premises':[]})
screens={}
rows=[]
for u in range(19):
 for e in range(2):
  for f in range(2):
   for g in range(2):
    t=u%10+(u+e)%10;r=(t+1)%10+(t+f)%10
    premise=(u+e)//10==1 and (t+f)//10==1 and (r+g)//10==1
    ok=not premise or u>=17;assert ok
    rows.append({'u':u,'t':t,'r':r,'e':e,'f':f,'g':g,'premises':premise,'conclusion':ok})
screens['high_triple']={'domain':'u0..18 and e/f/g bits; t/r determined exactly by the retained equations','rows':rows}
rows=[]
for base in range(8):
 for p in range(base+11):
  for e in range(2):
   b=(p+e)//10;u=(p+1)%10+(base+10+b)%10
   assert b<=1 and u<=16
   rows.append({'base':base,'p':p,'b':b,'e':e,'u':u,'conclusion':True})
screens['matched_high_next_upper']={'domain':'base0..7; p0..base+10; e bit; b/u determined by the exact equations','rows':rows}
rows=[]
for u in range(10):
 for e in range(2):
  for f in range(2):
   for g in range(2):
    t=u%10+(u+e)%10;r=t%10+(t+f)%10
    premise=(u+e)//10==0 and (t+f)//10==1 and (r+g)//10==1
    ok=not premise or u in [4,7,8,9];assert ok
    rows.append({'u':u,'t':t,'r':r,'e':e,'f':f,'g':g,'premises':premise,'conclusion':ok})
screens['four_next_values']={'domain':'u0..9 follows from the retained zero quotient; e/f/g bits and exact t/r','rows':rows}
rows=[];seen=set();expected={(9,4),(4,9),(7,11),(8,12),(9,13),(8,3)}
for p in range(3,15):
 for e in range(2):
  b=(p+e)//10;u=(p+1)%10+(14+b)%10;premise=u in [4,7,8,9]
  assert not premise or (u,p) in expected
  if premise:seen.add((u,p))
  rows.append({'p':p,'b':b,'e':e,'u':u,'premises':premise,'conclusion':True})
assert seen==expected
screens['four_predecessor_pairs']={'domain':'p3..14; e bit; b/u determined exactly','rows':rows,'exact_surviving_pairs':sorted(seen)}
put('CURRENT_SCALAR_DATA.json',{'schema':1,'status':'PASS_CURRENT_REPAIR_SCALAR_ARITHMETIC','screens':screens,'total_rows':sum(len(s['rows']) for s in screens.values()),'finite_screening_runs':1,'native_calls':0,'old_suites_rerun':0,'qualification':'New bounded arithmetic check of only the four failed joins. This is not Lean acceptance and does not replace the unchanged full literal audit.'})
for n,path in {
 'FAILED_SOURCE.lean':OLD/'LowerLongExitAncestorFilter.lean','UNCHANGED_FULL_AUDIT.lean':OLD/'LowerLongExitAncestorFilterAudit.lean',
 'ORIGINAL_SOURCE_CONSTRUCTION.json':OLD/'SOURCE_CONSTRUCTION.json','ORIGINAL_SOURCE_READBACK.json':OLD.parent/'readback/SOURCE_READBACK.json',
 'PRIOR_GENUINE_SOURCE_REVIEW.json':REVIEW/'packet/INDEPENDENT_SOURCE_REVIEW.json','PRIOR_GENUINE_SOURCE_READBACK.json':REVIEW/'readback/SOURCE_READBACK.json',
 'FAILED_COMPILE.log':FAIL/'packet/01_compile.log','FAILED_NATIVE_REPORT.json':FAIL/'packet/LEAN_VERIFICATION.json',
 'FAILED_CURRENT_SCOPE.json':FAIL/'packet/CURRENT_RESULT_SCOPE.json','FAILED_COMPLETE_READBACK.json':FAIL/'readback/SOURCE_READBACK.json',
 'CHECKED_LONG_EXIT_SCOPE.json':Path('/workspace/scratch/uniform-lower-long-exit-checked173/packet/CURRENT_RESULT_SCOPE.json'),
 'CHECKED_LONG_EXIT_READBACK.json':Path('/workspace/scratch/uniform-lower-long-exit-checked173/readback/SOURCE_READBACK.json')}.items():transfer(path,'reference/'+n)
scope={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED_PROOF_TERM_REPAIR','source':pin(P/'LowerLongExitAncestorFilter.lean'),'audit':pin(P/'LowerLongExitAncestorFilterAudit.lean'),
 'failed_source_candidate':'a09232d5f98a9f3ec971481a1be2bdb08615abf1','failed_source_readback':'cba2ece5ef554346bfdfbadf1449ccb343e09447',
 'failure_commit':'436a37b74dd05ede0d3ec6649caedad14baf05e8','failure_readback':'83d282e65145c2a215a0f501adcdf3b6d2baa093','failed_session':70543,
 'exact_inverse_groups':len(operations),'new_private_scalar_helpers':sorted(new_names),'existing_declaration_headers_exact':len(before),'public_arities':[31,30,32,51],
 'all_existing_public_types_and_actual51_body_exact':True,'full_literal_audit_exact':True,'whole_parent_retained':True,'same_selected_j_base_run':True,
 'all_eight_guards_retained':True,'base_zero_retained':True,'terminal_lower_mismatch_retained':True,'additional_public_premises':[],
 'prior_genuine_source_review':'af9a9eee395311df027d715a509e2a1a905149d9','prior_review_is_frozen_source_only_history':True,
 'current_genuine_repair_review':None,'native_authority':None,'native_calls':0,'old_suites_rerun':0,'finite_screening_runs':1,
 'accepted_input_map_count':65,'accepted_parent_stage_repeats_allowed':0,'new_object':None,
 'lower_full_history_lower_bound_seconds':'832.00232754599588','lower_comparable_native_seconds':'564.53848449399588',
 'historical_first_wrapper_overhead':'UNKNOWN','original153_ledger_unchanged':True,'global_admission':False,'P196':'UNDECIDED'}
put('SCOPE_AND_PROVENANCE.json',scope)
checks=[]
def check(n,ok):checks.append({'name':n,'pass':bool(ok)});assert ok,n
check('five exact whole-source inverse groups',len(operations)==5 and inverse==old)
for n,d in before.items():check('unchanged declaration header '+n,after[n]['header']==d['header'])
for n in new_names:check('new helper remains private '+n,after[n]['private'])
check('full actual51 proof exact',before['same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter']==after['same_u26_nine_one_fourteen_lower_long_exit_ancestor_filter'])
check('unchanged public eight-port proof',before['same_eight_lower_high_exit_next_ports']==after['same_eight_lower_high_exit_next_ports'])
check('complete audit exact',audit==(P/'LowerLongExitAncestorFilterAudit.lean').read_text())
check('imports exact',re.findall(r'^import (.+)$',text,re.M)==re.findall(r'^import (.+)$',old,re.M)==['LowerLongExitCarryPorts'])
check('four source queries exact',re.findall(r'^#print axioms (.+)$',text,re.M)==re.findall(r'^#print axioms (.+)$',old,re.M))
check('four audit queries preserved',len(re.findall(r'^#print axioms (.+)$',audit,re.M))==4)
check('no source sorry or axiom declarations',not re.search(r'\b(sorry|admit|axiom)\b',text))
check('all scalar current records pass',all(row['conclusion'] for screen in screens.values() for row in screen['rows']))
check('exact six predecessor pairs recovered',seen==expected)
check('native0 and no object',scope['native_calls']==0 and scope['new_object'] is None)
put('CURRENT_REPAIR_DATA.json',{'schema':1,'status':'PASS_CURRENT_PROOF_REPAIR_DATA','checks':checks,'passed':len(checks),'failed':0,'author77_rerun':0,'native_calls':0,'current_scalar_rows':sum(len(s['rows']) for s in screens.values())})
(P/'README.md').write_text('# AncestorFilter scalar normalization repair\n\nThe exact first compile failure is preserved. Five explicit whole-source inverse groups normalize the existing high-triple residue proof, add three private scalar interfaces and replace only the three rejected ambient arithmetic applications. All11 existing declaration headers, four public theorem types, complete actual51 proof and full literal audit remain byte-exact. SAME j/base/run, all eight returned guards, base zero and the terminal lower mismatch remain.\n\nThe new finite arithmetic screen covers only the four failed joins and recovers all six predecessor pairs. It is not Lean acceptance. The earlier source peer receipt remains frozen history; this current repair still needs genuine review and a new native grant. All accepted parents remain exact, with no stage repetition. Lower full-history832.00232754599588 and comparable native564.53848449399588 retain all failures and unknown earliest overhead. Original153 accounting is separate.\n')
for n in ['BUILD_REPAIR_PACKET.py','HIGH_TRIPLE_REPAIR.lean.txt','NEW_SCALAR_HELPERS.lean.txt']:transfer(R/n,n)
for hp in sorted((R/'history').iterdir()):transfer(hp,'history/'+hp.name)
files={str(x.relative_to(P)):x.read_text() for x in sorted(P.rglob('*')) if x.is_file()}
rows=[{'path':n,**pin(P/n)} for n in files]
(R/'PUBLICATION_BUNDLE.json').write_text(json.dumps({'files':files,'rows':rows},indent=2)+'\n')
print(json.dumps({'source':scope['source'],'audit':scope['audit'],'files':len(rows),'checks':len(checks),'scalar_rows':sum(len(s['rows']) for s in screens.values()),'native_calls':0}))
