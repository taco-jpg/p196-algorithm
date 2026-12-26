from pathlib import Path
import difflib, hashlib, json, re

BASE=Path('/workspace/scratch/ab208c869d0b/research_cache/frozen17_repair_diagnostic')
OUT=Path('/workspace/scratch/ab208c869d0b/research_cache/direct_downstream_three_review')
OUT.mkdir(parents=True,exist_ok=True)

def pin(b):
    if isinstance(b,str): b=b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

checks=[]
def check(name,ok,evidence=None):
    checks.append({'name':name,'pass':bool(ok),'evidence':evidence})
    if not ok: raise AssertionError(name)

modules=json.loads((BASE/'ORIGINAL_MODULES.json').read_text())
progress=json.loads((BASE/'RUN_PROGRESS.json').read_text())
targets=[
 ('FutureNinthCutsR1','ElevenSixFourteenFutureNinthCuts',1,1),
 ('FutureTenthCutsR1','ElevenSixFourteenFutureTenthCuts',2,2),
 ('FutureEleventhExitsR2','ElevenSixFourteenFutureEleventhExits',4,3)]
report_modules=[]
check('review_does_not_claim_bound_runtime',progress['runtime_full_manifest_verified'] is False)
check('recorded_old_compilations_zero',progress['old_compilations']==0)
check('recorded_old_replays_zero',progress['old_replays']==0)

def headers(s):
    return [(m.group(1),m.group(2)) for m in re.finditer(
      r'(?m)^theorem\s+([A-Za-z0-9_]+)([\s\S]*?) := by',s)]

for repair_name,short,index,full_count in targets:
    d=BASE/'repairs'/repair_name
    old_b=(d/'original.lean.txt').read_bytes();new_b=(d/'repaired.lean.txt').read_bytes()
    old=old_b.decode();new=new_b.decode()
    rr=json.loads((d/'REPAIR.json').read_text())
    module='P196.Direct196Nongrowth.'+short
    meta=next(x for x in modules if x['module']==module)
    prefix=repair_name+':'
    check(prefix+'original_pin_in_repair',pin(old_b)['sha256']==rr['original_source_sha256'])
    check(prefix+'new_pin_in_repair',pin(new_b)['sha256']==rr['repaired_source_sha256'])
    check(prefix+'original_source_matches_frozen_inventory',all(pin(old_b)[k]==meta['source'][k] for k in ['bytes','sha256','git_blob']))
    check(prefix+'no_new_assumptions_flag',rr['new_assumptions'] is False)
    old_headers=headers(old);new_headers=headers(new)
    check(prefix+'all_public_headers_byte_identical',old_headers==new_headers,{'names':[n for n,_ in new_headers]})
    check(prefix+'full_endpoint_count',len(new_headers)==full_count==len(meta['endpoints']))
    check(prefix+'endpoint_names_exact',[module+'.'+n for n,_ in new_headers]==meta['endpoints'])
    check(prefix+'imports_unchanged',re.findall(r'^import .+$',old,re.M)==re.findall(r'^import .+$',new,re.M))
    check(prefix+'imports_match_original_inventory',[x[7:] for x in re.findall(r'^import .+$',new,re.M)]==meta['imports'])
    check(prefix+'prelude_unchanged',old.split('theorem ',1)[0]==new.split('theorem ',1)[0])
    check(prefix+'no_new_axiom_or_placeholder',not re.search(r'\b(sorry|admit|unsafe|axiom)\b',new))
    changes=rr.get('changes',[rr.get('exact_repair')])
    made=old
    change_counts=[]
    for j,c in enumerate(changes):
        count=made.count(c['from'])
        check(prefix+'literal_'+str(j)+'_unique',count==1,{'from':c['from'],'to':c['to']})
        made=made.replace(c['from'],c['to'])
        change_counts.append(count)
    check(prefix+'complete_forward_reconstruction',made==new)
    back=new
    for c in reversed(changes):
        check(prefix+'reverse_literal_unique_'+str(len(back)),back.count(c['to'])==1)
        back=back.replace(c['to'],c['from'])
    check(prefix+'complete_reverse_reconstruction',back==old)
    diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original',tofile='r2' if repair_name.endswith('R2') else 'r1'))
    check(prefix+'exact_recorded_diff',diff==(d/'SOURCE.diff').read_text())
    if full_count>1:
        first=old.index('theorem '+old_headers[1][0])
        check(prefix+'earlier_reflection_width_proof_unchanged',old[:first]==new[:new.index('theorem '+new_headers[1][0])])
    for (name,head),ex,endpoint in zip(new_headers,meta['type_examples'],meta['endpoints']):
        ex_header=ex[:ex.index(' :=\n')]
        check(prefix+'full_audit_type_'+name,ex_header=='example'+head)
        check(prefix+'audit_application_'+name,ex[ex.index(' :=\n')+4:].strip().startswith(endpoint+' '))
    audit_path=BASE/'audits'/f'{index:02d}-{short}.lean'
    audit_b=audit_path.read_bytes();audit=audit_b.decode()
    check(prefix+'audit_matches_frozen_inventory',all(pin(audit_b)[k]==meta['audit'][k] for k in ['bytes','sha256','git_blob']))
    prints='\n'.join('#print axioms '+e for e in meta['endpoints'])+'\n'
    native=meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+prints
    canonical=meta['audit_header']+'\n\n'.join(x.rstrip() for x in meta['type_examples'])+'\n\n'+prints
    check(prefix+'native_audit_renderer_exact',native==audit)
    check(prefix+'canonical_audit_renderer_exact',canonical==audit)
    check(prefix+'audit_count',len(re.findall(r'^example$',audit,re.M))==full_count)
    check(prefix+'all_axiom_prints',re.findall(r'^#print axioms (.+)$',audit,re.M)==meta['endpoints'])
    check(prefix+'whole_parent_return_unchanged',old.count('refine ⟨hparent,?_⟩')==new.count('refine ⟨hparent,?_⟩')==1)
    check(prefix+'original_actual_call_arguments_unchanged',old.count('t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal')==new.count('t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal'))
    record=progress['module_records'][module]
    check(prefix+'diagnostic_record_new_source',record['source_sha256']==pin(new_b)['sha256'])
    check(prefix+'diagnostic_record_old_source',record['original_source_sha256']==pin(old_b)['sha256'])
    check(prefix+'diagnostic_record_full_audit',record['audit_sha256']==pin(audit_b)['sha256'] and record['full_types']==full_count)
    check(prefix+'selected_local_diagnostic_status',record['status']=='PASS_LOCAL_FULL_TYPE_DIAGNOSTIC')
    check(prefix+'exact_three_diagnostic_stages',[x['stage'] for x in record['records']]==['compile','replay','audit'])
    object_ids={x['object_sha256'] for x in record['records']}
    check(prefix+'recorded_same_object',len(object_ids)==1 and None not in object_ids)
    logs=[]
    for stage in record['records']:
        raw=Path(stage['log_path']).read_bytes();log=raw.decode()
        check(prefix+stage['stage']+'_log_pin',pin(raw)['bytes']==stage['log_bytes'] and pin(raw)['sha256']==stage['log_sha256'])
        check(prefix+stage['stage']+'_exit_zero',stage['exit_code']==0)
        check(prefix+stage['stage']+'_recorded_caps',stage['memory_bytes']==8589934592 and stage['cpu_seconds']==1200 and stage['wall_seconds']==1200 and stage['threads']==1)
        check(prefix+stage['stage']+'_no_reported_error',not re.search(r'error:|warning:|sorryAx',log))
        if stage['stage']!='replay':
            check(prefix+stage['stage']+'_strict_flags','-DwarningAsError=true' in stage['command'] and '-j1' in stage['command'])
            check(prefix+stage['stage']+'_endpoint_axioms',[m.group(1) for m in re.finditer(r"'([^']+)' depends on axioms:",log)]==meta['endpoints'])
        else:
            check(prefix+'replay_exact_module',log=='replaying '+module+'\n')
        if stage['stage']!='compile':
            check(prefix+stage['stage']+'_same_input_object',stage['input_object_sha256']==record['object_sha256'])
        logs.append({'stage':stage['stage'],'path':stage['log_path'],'pin':pin(raw),'record':stage,'raw_log':log})
    obj=BASE/'work'/Path(*module.split('.')).with_suffix('.olean')
    ob=obj.read_bytes()
    check(prefix+'current_diagnostic_object_pin',pin(ob)['sha256']==record['object_sha256'] and len(ob)==record['object_bytes'])
    staged=BASE/'work'/Path(*module.split('.')).with_suffix('.lean')
    check(prefix+'staged_source_exact',staged.read_bytes()==new_b)
    prior=next(x for x in progress['prior_attempts'] if x['module']==module and x['source_sha256']==pin(old_b)['sha256'])
    check(prefix+'original_failure_has_only_compile',[s['stage'] for s in prior['records']]==['compile'])
    failed=prior['records'][0];failed_raw=Path(failed['log_path']).read_bytes();failed_log=failed_raw.decode()
    check(prefix+'original_failure_log_pin',pin(failed_raw)['bytes']==failed['log_bytes'] and pin(failed_raw)['sha256']==failed['log_sha256'])
    check(prefix+'original_failure_exit_one',failed['exit_code']==1)
    check(prefix+'original_failure_no_object',failed['object_sha256'] is None and failed['input_object_sha256'] is None)
    check(prefix+'original_failure_actual_errors_present','error:' in failed_log and 'omega could not prove' in failed_log)
    if repair_name=='FutureNinthCutsR1':
        check(prefix+'observed_failure_line',':72:39: error:' in failed_log)
    elif repair_name=='FutureTenthCutsR1':
        check(prefix+'observed_failure_line',':108:41: error:' in failed_log)
    else:
        check(prefix+'observed_alias_and_let_errors','has type\n  Nat → Nat' in failed_log and ':181:63: error:' in failed_log)
        check(prefix+'generic_profile_retained_exact','have hGenericFull := hGeneric' in new and 'refine ⟨hL18,hGenericFull,hRB10,?_,?_,?_⟩' in new)
        check(prefix+'two_exact_phi_transitivity_terms',new.count('hEq.symm.trans hRB17')==2)
        check(prefix+'width_change_precedes_intro','change Q 5 = 16 ∨ Q 5 = 17 → 21 ≤ L ∧ (Q 5 = 17 → 23 ≤ L)\n  intro hhigh' in new)
    report_modules.append({
      'module':module,'repair_directory':str(d),'full_types':full_count,
      'files':{n:pin((d/n).read_bytes()) for n in ['original.lean.txt','repaired.lean.txt','REPAIR.json','SOURCE.diff']},
      'audit':{'path':str(audit_path),'pin':pin(audit_b),'original_locator':meta['audit']},
      'original_source_locator':meta['source'],
      'public_headers':[{'name':n,'pin':pin(h),'body':h} for n,h in new_headers],
      'changes':changes,'local_diagnostic':{'record':record,'logs':logs,'object_pin':pin(ob)},
      'original_diagnostic_failure':{'record':prior,'log_pin':pin(failed_raw),'raw_log':failed_log},
      'mathematical_statement_modified':False,'proof_source_bytes_changed':True,'new_public_hypotheses':False
    })

findings=[
 'Ninth reverses the existing R(L-8)=R(L-9) equality and composes it with R(L-8)=Q5-16; the result is the exact required R(L-9)=Q5-16.',
 'Tenth uses the identical equality argument at indices9 and10; the pre-existing reflection/parity width proof remains byte-identical.',
 'Both replacements remove only the failed arithmetic tactic. They introduce no fact stronger than the two already-present equalities.',
 'Exits normalizes the present Q5 disjunction against the local Q definition before arithmetic; the proposition is definitionally identical.',
 'The three eta/theta/phi changes only expose actual carries at L-11, definitionally matching the transport index10+1.',
 'The exit cover change only exposes the present SAME u10 coefficient. It does not introduce a new disjunction.',
 'Under Q5=17, the retained equality R(L-10)=Q5-16 yields the new local alias R(L-10)=1.',
 'Each phi=1 result is exact equality transitivity from R(L-10)=phi and R(L-10)=1.',
 'The entire generic transport object is saved as hGenericFull and returned unchanged before the case-specific consequences.',
 'The width wrapper change exposes its already-stated implication beneath leading lets before intro. The original log confirms intro had instead introduced a row-valued let binder.',
 'The Q16/Q17 parent conclusions, original canonical row, original clocks and palindrome premise are byte-identical in all six public headers.',
 'All three unchanged reflection/center-width arguments remain outside the repair delta; no induction, census or new scalar case proof is introduced.',
 'All three full audits are byte-identical to frozen inventory and regenerate under both the native join renderer and the canonical trim/two-LF renderer.',
 'Every observed original failure is retained with its original source and error log. The source repair does not erase or relabel failed diagnostics.',
 'The selected diagnostic records show strict compile, SAME-object replay and full-type audit success. This review checks their recorded bytes and does not execute Lean or the checker.',
 'The shared full runtime manifest remains explicitly unbound; neither these local diagnostics nor this source review claims canonical acceptance.'
]
report={
 'schema':'p196-independent-downstream-three-source-repair-review/v1',
 'status':'PASS_INDEPENDENT_SOURCE_API_FULL_TYPE_REPAIR_REVIEW',
 'reviewer':'direct196_frontier','author':'root',
 'independence':'Reviewer did not author or edit the three repairs and did not execute native tools.',
 'modules':report_modules,'check_count':len(checks),'checks':checks,
 'mathematical_findings':findings,'mathematical_finding_count':len(findings),
 'total_unchanged_public_endpoints':6,
 'scope':'Ninth R1, Tenth R1 and EleventhExits R2 only. FutureEighth remains with its assigned independent reviewer.',
 'native_execution_by_reviewer':0,'checker_execution_by_reviewer':0,'old_native_execution_by_reviewer':0,
 'canonical_acceptance_claim':False,'source_edits_by_reviewer':0,'ref_mutations':0,
 'progress_file_observation':{
   'file_pin':pin((BASE/'RUN_PROGRESS.json').read_bytes()),
   'overall_status':progress['status'],'overall_failed_module':progress.get('failed_module'),
   'interpretation':'The overall progress status remains historical/cumulative; only the exact selected module records are reported as local diagnostic PASS.'},
 'review_program':{'path':str(Path(__file__)),'pin':pin(Path(__file__).read_bytes())}
}
raw=json.dumps(report,ensure_ascii=False,indent=2)+'\n'
(OUT/'direct_source_repair_review.json').write_text(raw)
print(json.dumps({'status':report['status'],'check_count':len(checks),'mathematical_findings':len(findings),'review':pin(raw),'path':str(OUT/'direct_source_repair_review.json')},ensure_ascii=False))
