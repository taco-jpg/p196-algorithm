import pathlib,json,re,hashlib
P=pathlib.Path('/tmp/p196-root95-m220-repair-review');I=json.loads((P/'INPUTS.json').read_text());s=I['source'];a=I['audit']
old=pathlib.Path('/tmp/p196-root95-selected-m220-inputs/FourteenTwoSevenSixIncoming.lean').read_text();oa=pathlib.Path('/tmp/p196-root95-selected-m220-inputs/FourteenTwoSevenSixIncoming.audit.lean').read_text()
prior=pathlib.Path('/tmp/p196-root95-m220-review/COMBINED_REVIEW.json').read_bytes();priorR=json.loads(prior)
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
checks=[]
def C(n,v,detail=''):checks.append(dict(id=n,passed=bool(v),detail=detail))
prefix='Actual196FourteenSourceEighteenZeroReturn.'
expected=old.replace('actual_width_four_positive ',prefix+'actual_width_four_positive ').replace('image_four ',prefix+'image_four ')
C('exact_four_qualifications_only',s==expected and old.count('actual_width_four_positive ')==old.count('image_four ')==2)
C('exact_new_source_pin',len(s.encode())==19271 and pin(s.encode())['git_blob']=='8ffae1697afedfbee6bf21d1a4efd449b60c607f')
C('exact_plus168_bytes',len(s.encode())-len(old.encode())==168)
C('whole_audit_literal',a==oa and pin(a.encode())['git_blob']=='bc934c88d51ae047627a5c53399e73630e9bf557')
name=priorR['endpoints'][0];short=name.rsplit('.',1)[1]
raw=re.search(r'^theorem '+short+r'([\s\S]*?)\s*:=',s,re.M).group(1).rstrip()
C('literal_full2071byte_type',raw==priorR['raw_public_types'][name] and len(raw.encode())==2071)
C('twelve_callers_literal',name+' '+' '.join(priorR['argument_order'][name]) in a and len(priorR['argument_order'][name])==12)
C('retained_whole_source_review',priorR['checks_passed']==55 and priorR['checks_failed']==0 and priorR['source']['git_blob']=='1208d469df6f180d7eff0bab5c13b6cb9bd38a0b')
B=priorR['complete_imported_interfaces']['P196.Actual196FourteenSourceEighteenZeroReturnStructure']
C('actual_defining_supplier_exact',B['source']['git_blob']=='618e22904cdfe5b1c7b977622368ec87ecc10c6d' and all(pin(pathlib.Path(B['object']['path']).read_bytes())[k]==B['object'][k] for k in ['bytes','sha256','git_blob']))
text=pathlib.Path(B['source']['path']).read_text();defs={}
for n in ['actual_width_four_positive','image_four']:
 x=re.search(r'^theorem '+n+r'([\s\S]*?)\s*:=',text,re.M);defs[n]=x.group(1).rstrip()
 C(n+'_chosen_type_literal',defs[n]==B['complete_imported_interfaces'][n])
C('no_reordered_arguments',s.count(prefix+'actual_width_four_positive k W d')==2 and s.count(prefix+'image_four q L W d')==2)
failed=pathlib.Path('/tmp/p196-root95-selected-m220-run-1/p196-root95-evidence/targets/FourteenTwoSevenSixIncoming')
fr=json.loads((failed/'RESULT.json').read_text());log=(failed/'compile.stdout.log').read_text()
C('original_failure_is_preserved',not fr['accepted'] and fr.get('object') is None and log.count('error: ambiguous, possible interpretations')==4)
C('recovery_sorry_not_accepted','sorryAx' in log and not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe)\b',s+a))
R=dict(schema='p196-distinct-measured-repair-review-v1',status='SOURCE_API_PASS_NATIVE_PENDING' if all(x['passed'] for x in checks) else 'REVIEW_HAS_BLOCKERS',reviewer='Root95/Serotine95',source_author='M193/Serotine659',reviewed_commit='91f3332e076690402a2cc0b4764a926adab4b6da',module=priorR['module'],source=pin(s.encode()),audit=pin(a.encode()),endpoints=[name],raw_public_types={name:raw},argument_order=priorR['argument_order'],full_type_count=1,explicit_caller_argument_count=12,checks_passed=sum(x['passed'] for x in checks),checks_failed=sum(not x['passed'] for x in checks),checks=checks,retained_whole_mathematical_source_review=dict(commit='6ca75485bef1a77b962a4df02c3fb29db3dc330d',pin=pin(prior),observations=55,native_compatibility_gap='Four unqualified helper calls were ambiguous in the first actual compile; the earlier source review did not establish native compatibility.'),chosen_supplier=B,full_chosen_helper_types=defs,original_failure=dict(result=pin((failed/'RESULT.json').read_bytes()),compile_stdout=pin((failed/'compile.stdout.log').read_bytes()),accepted=False,seconds=fr['stages'][0]['elapsed_seconds']),source_delta_bytes=168,public_type_changed=False,audit_changed=False,native_acceptance=False,findings=['The only changes fully qualify four existing applications to the exact supplier whose complete types were already bound. All mathematical calculations, two SAME witnesses, carry vectors and the conditional CP152 history remain literal.','The prior full mathematical review is retained. The original compile ambiguity and rejected recovery sorryAx are preserved; the repaired target has not yet run.'],operations=dict(native_invocations=0,accepted_provider_rebuilds=0,accepted_provider_replays=0))
(P/'COMBINED_REVIEW.json').write_text(json.dumps(R,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status=R['status'],checks_passed=R['checks_passed'],checks_failed=R['checks_failed'],failed=[x for x in checks if not x['passed']],supplier_object=B['object'],report=pin((P/'COMBINED_REVIEW.json').read_bytes()))))
