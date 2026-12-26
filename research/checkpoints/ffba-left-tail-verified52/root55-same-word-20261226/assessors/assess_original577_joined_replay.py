#!/usr/bin/env python3
"""One original-result annex; no proof execution or previous assessment rerun."""
import json
SPEC=json.loads('{"next_count":577,"root":"/workspace/library-files/.p196-ffba-runtime39-private/phase35_j8_exclusion_f516_54","module":"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveFiveEightExclusion","source_sha256":"f516cdc93b3632d4ae6f291a7fd6e5d3c49efd46d7e9e812aded43d2559d7774","object_sha256":"1fcd53e3bafcc06251637faafe99c006e25008183781c496e3c127936f20de4f","receipt_sha256":"eb6c8f1e2711c58b72926703bc1564df90d03558d19b44714e16c4eb145982d4","result_sha256":"74e6d761ceccbfb04d27427ff41470f381a8777d9f69af29e4b3d7f12a57370d","context_sha256":"9237801e2f0c514b999759a983bb6c25bc54956703660546ca9c590098e6cacc","original_status":"PASS_ORIGINAL_COMPILE_PLUS_CONTINUED_SAME_OBJECT_REPLAY","endpoints":["UniformCapLeftTailDynamics.PhaseThirtyFiveFiveEightExclusion.phase38_six_seven_suffix_bound","UniformCapLeftTailDynamics.PhaseThirtyFiveFiveEightExclusion.phase36_five_eight_incompatible","UniformCapLeftTailDynamics.PhaseThirtyFiveFiveEightExclusion.returning_phase35_five_third_not_eight"],"audit_count":3,"actual_count":573,"actual_core_sha256":"77cb347ed4591d207624e3161a38d2eb7f6e62050dac3216723c58b813712fd9","prior_core_sha256":"7706aedbabd84f917db864b062c6afd63ce3d46378fb6d3215d9956be1b7f8dc","prior_review_sha256":"a5e2798f2b01fa922fd1e1db41c5ca35c63662b3dbd6b5ddf823e000d6090a83","prior_failures":[{"path":"/workspace/library-files/.p196-ffba-runtime39-private/phase35_j8_exclusion_54485_54/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseThirtyFiveFiveEightExclusion/20261226T015324898243Z/receipt.json","sha256":"341d0985d98b03f37e1d4f9f85dfbf1e4cc7122c38d64281e6407b32e9c6e38c","source_sha256":"54485e0441c7b0b434ba523688e49ebe6aabeea4a9042290911a5049df682fb7","compile_exit":1}],"joined_result":"/workspace/library-files/.p196-ffba-runtime39-private/phase35_j8_f516_replay_completion55/joined_result.json","replay_root":"/workspace/library-files/.p196-ffba-runtime39-private/phase35_j8_f516_replay_completion55","original_compile_receipt":"/workspace/library-files/.p196-ffba-runtime39-private/phase35_j8_exclusion_f516_54/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseThirtyFiveFiveEightExclusion/20261226T020139286106Z/receipt.json","original_compile_receipt_sha256":"cbf1db744d2ac23339aafa9f4ab15be38cf87caf35bc1c86cbeeb7245d7367f2"}')

from pathlib import Path
import hashlib,importlib.util,json,re
P=Path('/workspace/scratch/ffba608bf883/p196-runtime')
HELPER=P/'root42/original40_acceptance531_candidate/assess_original531.py'
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(HELPER.read_bytes())=='f719f5dd9b4c321d64e447c5a31771355e919d108000745e76396b61e4f250f8'
imp=importlib.util.spec_from_file_location('original_evidence_data_helpers',HELPER)
h=importlib.util.module_from_spec(imp);imp.loader.exec_module(h)
NEXT=SPEC['next_count'];PREV=NEXT-1;ACTUAL=SPEC['actual_count']
PRIOR=h.B/f'accepted{PREV}_original_annex';OUT=h.B/f'accepted{NEXT}_original_annex'
ROOT=Path(SPEC['root']);M=SPEC['module'];SS=SPEC['source_sha256'];OS=SPEC['object_sha256'];RS=SPEC['receipt_sha256']
def prior(name,sha):
    raw=(PRIOR/name).read_bytes();h.ck('exact adopted '+name,H(raw)==sha);return json.loads(raw)

def joined_builder(result,endpoints):
    """Bind the original successful compile and a distinct continued checker receipt."""
    source=ROOT/h.rel(M,'.lean');obj=ROOT/h.rel(M,'.olean')
    text=h.pin(source,SS,True);h.pin(obj,OS)
    rp=Path(SPEC['original_compile_receipt'])
    old=h.js(rp,SPEC['original_compile_receipt_sha256'])
    newroot=Path(SPEC['replay_root'])
    r=h.js(newroot/'receipt.json',RS)
    h.ck('explicit joined target',result['original_compile_receipt']==str(rp) and result['original_compile_receipt_sha256']==SPEC['original_compile_receipt_sha256'] and result['replay_receipt']==str(newroot/'receipt.json') and result['replay_receipt_sha256']==RS)
    h.ck('same source object tools',old['module']==r['module']==M and old['source_sha256']==r['source_sha256']==SS and old['olean_sha256']==r['olean_sha256']==OS and old['lean_sha256']==r['lean_sha256']==h.LEAN_SHA and old['checker_sha256']==r['checker_sha256']==h.CHECKER_SHA)
    h.ck('original incomplete compile preserved',old['passed'] is False and old['source_unchanged'] is True and old['source']==str(source) and rp.parent.parent==ROOT/'verification'/M.replace('.','_'))
    h.ck('original snapshot exact',old['source_snapshot']==str(rp.parent/'source.lean') and h.pin(rp.parent/'source.lean',SS,True)==text)
    h.ck('single completed original compile',len(old['steps'])==1 and old['steps'][0]['name']=='compile' and type(old['steps'][0]['exit_code']) is int and old['steps'][0]['exit_code']==0)
    cs=old['steps'][0]
    h.ck('exact compile command log',cs['command']==[h.LEAN,'-j1','-o',str(obj),str(source)] and cs['log']==str(rp.parent/'compile.log') and cs['log_sha256']==result['original_compile_log_sha256'])
    log=h.pin(Path(cs['log']),cs['log_sha256'],True)
    h.ck('same compile authority',r['original_compile_authority']['receipt']==str(rp) and r['original_compile_authority']['receipt_sha256']==SPEC['original_compile_receipt_sha256'] and r['original_compile_authority']['step']==cs)
    h.ck('single completed continued checker',r['passed'] is True and r['status']==result['status']==SPEC['original_status'] and len(r['steps'])==1 and r['steps'][0]['name']=='official_kernel_replay' and type(r['steps'][0]['exit_code']) is int and r['steps'][0]['exit_code']==0)
    step=r['steps'][0]
    h.ck('same-object checker command',step['command']==[h.CHECKER,M] and step['log']==str(newroot/'official_kernel_replay.log'))
    h.pin(Path(step['log']),step['log_sha256'])
    h.ck('old empty replay log retained',h.pin(rp.parent/'official_kernel_replay.log','e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',True)=='')
    h.ck('original not relabeled',not (ROOT/'original_result.json').exists() and not (rp.parent.parent/'latest.json').exists() and result['original_gate_completion_claim'] is False and r['original_gate_completion_claim'] is False and result['accepted_core_updated'] is False)
    h.ck('old checker completion remains unknown',r['original_checker_step_may_have_started'] is True and r['original_checker_completion_record_available'] is False)
    parsed=h.axioms(log)
    h.ck('three exact original audits',list(parsed)==endpoints and parsed==r['axioms']==result['axioms'] and r['axiom_audit_passed'] is True and all(set(a)<=h.ALLOWED for a in parsed.values()))
    printed=re.findall(r'^#print axioms\s+(\S+)\s*$',text,re.M);resolved=[]
    for name in printed:
        matches=[ep for ep in endpoints if ep==name or ep.endswith('.'+name)]
        h.ck('unique original audit endpoint '+name,len(matches)==1);resolved.extend(matches)
    h.ck('source audit declarations',resolved==endpoints)
    h.ck('actual original context unchanged',r['actual_original_execution_context']==result['accepted_context'])
    h.ck('no target or accepted compilation/replay',r['compiler_invocations']==result['compiler_invocations']==r['accepted_compilations']==r['accepted_replays']==result['accepted_compilations']==result['accepted_replays']==0 and r['target_checker_invocations']==1)
    h.ck('same object/context and original receipt unchanged',all(r[k] is True for k in ['source_unchanged','object_unchanged','accepted_imports_unchanged','original_receipt_unchanged']))
    h.ck('no new audit invocation',r['audit_origin']=='EXACT_ORIGINAL_COMPILE_STDOUT_NO_NEW_AUDIT_INVOCATION' and r['separate_imported_audit_claimed'] is False)
    control=h.B/'source_repairs55/j8_replay_completion'
    for name,key,expected in [('complete_unfinished_replay.py','wrapper_sha256','00cd89f4219b7fc2815ed63e8b8775df23e8b96d21d49410c50d74f30b7140fc'),('inputs.json','config_sha256','81232071610b07c4f9fb418773aa218b39f1b815865c93dc44b8a56c40f3c1f8')]:
        h.pin(control/name,expected);h.ck('executed continuation control '+name,r[key]==expected)
    h.pin(h.B/'continuation40/trusted_build.py','28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00')
    h.pin(Path(h.LEAN),h.LEAN_SHA);h.pin(Path(h.CHECKER),h.CHECKER_SHA)
    return r,text,source,obj

def main():
    h.ck('fresh annex output',not OUT.exists());OUT.mkdir()
    core=prior(f'core{PREV}.json',SPEC['prior_core_sha256']);review=prior('review.json',SPEC['prior_review_sha256'])
    h.ck('adopted predecessor PASS',core['accepted_count']==len(core['pairs'])==PREV and review['status']=='PASS_ORIGINAL_EVIDENCE_ONLY')
    rich=prior(f'accepted{PREV}.json',review['outputs'][f'accepted{PREV}.json']['sha256'])
    origins=prior(f'accepted{PREV}_origins.json',review['outputs'][f'accepted{PREV}_origins.json']['sha256'])
    identity=lambda rows:[{k:r[k] for k in ('module','source_sha256','object_sha256')} for r in rows]
    h.ck('ordered predecessor rich identity',[h.pair(x) for x in rich]==core['pairs'])
    h.ck('ordered predecessor origin identity',len(origins)==PREV and identity(origins)==identity(core['pairs']))
    execution_core=h.js(h.B/f'accepted{ACTUAL}_original_annex'/f'core{ACTUAL}.json',SPEC['actual_core_sha256'])
    h.ck('actual original context is exact prefix',execution_core['accepted_count']==len(execution_core['pairs'])==ACTUAL and execution_core['pairs']==core['pairs'][:ACTUAL])
    result=h.js(Path(SPEC['joined_result']),SPEC['result_sha256']);context=result['accepted_context']
    h.ck('native original context exact',h.js(ROOT/'accepted_context.json',SPEC['context_sha256'])==context)
    h.ck('original source object receipt identity',result['module']==M and result['source_sha256']==SS and result['object_sha256']==OS and result['replay_receipt_sha256']==RS)
    h.ck('actual in-module audit count and names',result['status']==SPEC['original_status'] and list(result['axioms'])==SPEC['endpoints'] and len(result['axioms'])==SPEC['audit_count'] and result['separate_imported_audit_claimed'] is False and result['p196_decided'] is False)
    h.ck('actual context no accepted replay',context['count']==ACTUAL and context['accepted_core_sha256']==SPEC['actual_core_sha256'] and context['accepted_compilations']==context['accepted_replays']==0 and context['audit_kind']=='ORIGINAL_IN_MODULE_AXIOM_AUDIT' and context['source_sha256']==SS and context['one_native_attempt_only'] is True)
    r,text,source,obj=joined_builder(result,SPEC['endpoints'])
    direct=h.imports(text)
    h.ck('exact original dependency closure',h.closure(direct,{x['module']:x for x in execution_core['pairs']})==context['closure'])
    inputs=h.js(Path(SPEC['replay_root'])/'input_bindings.json')
    by={x['module']:x for x in execution_core['pairs']}
    for name in context['closure']:
        for ext,key in [('.lean','source_sha256'),('.olean','object_sha256')]:
            p=ROOT/h.rel(name,ext);row=h.pin(p,by[name][key])
            h.ck('same bound original import '+str(p),str(p) in inputs and inputs[str(p)]['sha256']==row['sha256'] and inputs[str(p)]['bytes']==row['bytes'] and not(p.stat().st_mode&0o222))
    h.ck('same actual audit results',r['axioms']==result['axioms'])
    h.ck('new module absent from predecessor',all(x['module']!=M for x in core['pairs']))
    preserved=[]
    for f in SPEC['prior_failures']:
        p=Path(f['path']);raw=p.read_bytes();fr=h.js(p,f['sha256'])
        h.ck('old failed attempt remains unaccepted '+f['sha256'],fr['passed'] is False and fr['module']==M and fr['source_sha256']==f['source_sha256'])
        st=fr['steps'][0]
        h.ck('old failed compile unchanged '+f['sha256'],len(fr['steps'])==1 and st['name']=='compile' and st['exit_code']==f['compile_exit'])
        h.pin(Path(st['log']),st['log_sha256'])
        preserved.append({'path':str(p),'sha256':H(raw),'bytes':len(raw),'source_sha256':fr['source_sha256'],'compile_exit':st['exit_code'],'log_sha256':st['log_sha256'],'acceptance_claimed':False})
    new={'module':M,'source_sha256':SS,'object_sha256':OS,'imports':direct};pairs=core['pairs']+[new]
    h.ck('exact ordered one-module extension',len(pairs)==NEXT and pairs[:PREV]==core['pairs'] and sum(x['module']==M for x in pairs)==1)
    h.ck('adopted interrupted544 authority retained',review['original544_gate_status']=='INCOMPLETE' and review['original544_whole_gate_passed'] is False)
    h.ck('fixed544 plan unchanged',H((h.B/'continuation544/plan.json').read_bytes())=='16a730909c71561b080f344ec1a634bb73e053c4d50026c1bffc1cc29a16e73c')
    authority={'receipt':result['replay_receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT','endpoints':SPEC['endpoints'],'axioms':result['axioms'],'separate_imported_audit_claimed':False,'kind':'ORIGINAL_COMPILE_PLUS_CONTINUED_OFFICIAL_REPLAY','original_compile_receipt':SPEC['original_compile_receipt'],'original_compile_receipt_sha256':SPEC['original_compile_receipt_sha256'],'joined_result_sha256':SPEC['result_sha256'],'original_gate_completion_claim':False,'actual_execution_accepted_count':ACTUAL,'actual_execution_core_sha256':SPEC['actual_core_sha256']}
    rich.append(new|{'source_relative':h.rel(M,'.lean'),'object_relative':h.rel(M,'.olean'),'acceptance_authority':authority})
    origins.append(new|{'root':str(ROOT),'source':str(source),'object':str(obj),'receipt':result['replay_receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT','authority_kind':'ORIGINAL_COMPILE_PLUS_CONTINUED_OFFICIAL_REPLAY','original_compile_receipt':SPEC['original_compile_receipt'],'original_compile_receipt_sha256':SPEC['original_compile_receipt_sha256'],'replay_completion_root':SPEC['replay_root']})
    h.ck('exact rich origin extension',[h.pair(x) for x in rich]==pairs and identity(origins)==identity(pairs))
    h.OUT=OUT;outputs={}
    values=[(f'core{NEXT}.json',{'schema':f'p196-accepted{NEXT}-core/v1','accepted_count':NEXT,'previous_accepted_count':PREV,'previous_core_sha256':SPEC['prior_core_sha256'],'original544_whole_gate_passed':False,'new_original_compile_receipt_sha256':SPEC['original_compile_receipt_sha256'],'new_continued_replay_receipt_sha256':RS,'pairs':pairs}),(f'accepted{NEXT}.json',rich),(f'accepted{NEXT}_origins.json',origins),('new_joined_pass.json',result),('preserved_prior_failures.json',preserved),('checks.json',h.C),('evidence_index.json',list(h.E.values()))]
    for name,value in values:outputs[name]=h.save(name,value)
    report=h.save('review.json',{'status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':NEXT,'adopted_prior_count':PREV,'adopted_prior_review_sha256':SPEC['prior_review_sha256'],'prior_assessment_rerun':False,'newly_qualified_modules':1,'new_compilations':0,'continued_checker_receipts':1,'original_in_module_axiom_audits_retained':SPEC['audit_count'],'new_audit_invocations':0,'authority':authority,'original_interrupted_gate_completion_claim':False,'separate_imported_audit_claimed':False,'actual_execution_accepted_count':ACTUAL,'actual_execution_core_sha256':SPEC['actual_core_sha256'],'original544_gate_status':'INCOMPLETE','original544_whole_gate_passed':False,'original544_plan_unchanged':True,'unrelated_original_failures_preserved':True,'specifically_bound_prior_failures':preserved,'proof_calls':0,'archive_calls':0,'original_mutations':0,'checks_passed':len(h.C),'outputs':outputs,'validator_sha256':H(Path(__file__).read_bytes())})
    print(json.dumps({'status':'PASS','accepted_count':NEXT,'checks':len(h.C),'review':report,'core':outputs[f'core{NEXT}.json']}))
if __name__=='__main__':
    try:main()
    except Exception as ex:
        if OUT.is_dir():(OUT/'failure.json').write_text(json.dumps({'status':'FAILED_NO_ACCEPTANCE','error':str(ex),'checks':h.C},indent=2)+'\n')
        raise

