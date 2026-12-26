#!/usr/bin/env python3
"""One original-result annex; no proof execution or previous assessment rerun."""
import json
SPEC=json.loads('{"next_count":576,"root":"/workspace/library-files/.p196-ffba-runtime39-private/second_nine_low_c671_recovery55","module":"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeSecondNineLowSources","source_sha256":"c671d7ee8d3260037af42813c12f2f0f041ca27d4c6838cf35b5b4ba4b82be33","object_sha256":"2c41d6b5718d66eed843639e336a0f292f26f13f753616c96e0214072ae9958b","receipt_sha256":"547c3bc85e0098be49985ffd7f2266435dff12b57d8c35da7ce8938905ce490b","result_sha256":"44f9493ea7e7cee4039968b211311d3c42c6dccedb8cf8fe515a4157a82c9805","context_sha256":"3c202aa96ae46a20eab5ab1e9c1870752d75f6716ce320c960d137b6dcf4cbf1","original_status":"PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_2_IN_MODULE_AXIOM_AUDITS","endpoints":["UniformCapLeftTailDynamics.PhaseThirtyThreeSecondNineLowSources.phase32_ten_source_head_bound","UniformCapLeftTailDynamics.PhaseThirtyThreeSecondNineLowSources.returning_phase12_two_head4_second9_low_sources"],"audit_count":2,"actual_count":574,"actual_core_sha256":"ba0a9fdd214d258bbae91e1c01bf3fae50df960d15c70989dc40efe6f655fe3a","prior_core_sha256":"a95e60ef6e110c8521bd8eeb53068a2e886b88ccf0e971e6fc1f8240e18d6f78","prior_review_sha256":"27ef61c8061b8ea326f3b18de92e81f59aea11567f1f8e389988415e89994575","prior_failures":[{"path":"/workspace/library-files/.p196-ffba-runtime39-private/second_nine_low_1543_54/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseThirtyThreeSecondNineLowSources/20261226T015324872266Z/receipt.json","sha256":"5d783358fc29da17463df4217f17e1985d28fe25ed8ba76618ac4f30a4122d2a","source_sha256":"1543e3632562cb75a1e5123a9f9258fab6c1678f5bd9287ee4cbe0a8cb09d401","compile_exit":1}]}')

from pathlib import Path
import hashlib,importlib.util,json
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
    result=h.js(ROOT/'original_result.json',SPEC['result_sha256']);context=result['accepted_context']
    h.ck('native original context exact',h.js(ROOT/'accepted_context.json',SPEC['context_sha256'])==context)
    h.ck('original source object receipt identity',result['module']==M and result['source_sha256']==SS and result['object_sha256']==OS and result['receipt_sha256']==RS)
    h.ck('actual in-module audit count and names',result['status']==SPEC['original_status'] and list(result['axioms'])==SPEC['endpoints'] and len(result['axioms'])==SPEC['audit_count'] and result['separate_imported_audit_claimed'] is False and result['p196_decided'] is False)
    h.ck('actual context no accepted replay',context['count']==ACTUAL and context['accepted_core_sha256']==SPEC['actual_core_sha256'] and context['accepted_compilations']==context['accepted_replays']==0 and context['audit_kind']=='ORIGINAL_IN_MODULE_AXIOM_AUDIT' and context['source_sha256']==SS and context['one_native_attempt_only'] is True)
    r,text,source,obj=h.builder(ROOT,M,SS,OS,result['receipt'],RS,SPEC['endpoints'],True)
    direct=h.imports(text)
    h.ck('exact original dependency closure',h.closure(direct,{x['module']:x for x in execution_core['pairs']})==context['closure'])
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
    authority={'receipt':result['receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT','endpoints':SPEC['endpoints'],'axioms':result['axioms'],'separate_imported_audit_claimed':False,'original_result_sha256':SPEC['result_sha256'],'actual_execution_accepted_count':ACTUAL,'actual_execution_core_sha256':SPEC['actual_core_sha256']}
    rich.append(new|{'source_relative':h.rel(M,'.lean'),'object_relative':h.rel(M,'.olean'),'acceptance_authority':authority})
    origins.append(new|{'root':str(ROOT),'source':str(source),'object':str(obj),'receipt':result['receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT'})
    h.ck('exact rich origin extension',[h.pair(x) for x in rich]==pairs and identity(origins)==identity(pairs))
    h.OUT=OUT;outputs={}
    values=[(f'core{NEXT}.json',{'schema':f'p196-accepted{NEXT}-core/v1','accepted_count':NEXT,'previous_accepted_count':PREV,'previous_core_sha256':SPEC['prior_core_sha256'],'original544_whole_gate_passed':False,'new_original_standalone_receipt_sha256':RS,'pairs':pairs}),(f'accepted{NEXT}.json',rich),(f'accepted{NEXT}_origins.json',origins),('new_original_pass.json',result),('preserved_prior_failures.json',preserved),('checks.json',h.C),('evidence_index.json',list(h.E.values()))]
    for name,value in values:outputs[name]=h.save(name,value)
    report=h.save('review.json',{'status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':NEXT,'adopted_prior_count':PREV,'adopted_prior_review_sha256':SPEC['prior_review_sha256'],'prior_assessment_rerun':False,'new_original_standalone_passes':1,'new_in_module_axiom_audits':SPEC['audit_count'],'separate_imported_audit_claimed':False,'actual_execution_accepted_count':ACTUAL,'actual_execution_core_sha256':SPEC['actual_core_sha256'],'original544_gate_status':'INCOMPLETE','original544_whole_gate_passed':False,'original544_plan_unchanged':True,'unrelated_original_failures_preserved':True,'specifically_bound_prior_failures':preserved,'proof_calls':0,'archive_calls':0,'original_mutations':0,'checks_passed':len(h.C),'outputs':outputs,'validator_sha256':H(Path(__file__).read_bytes())})
    print(json.dumps({'status':'PASS','accepted_count':NEXT,'checks':len(h.C),'review':report,'core':outputs[f'core{NEXT}.json']}))
if __name__=='__main__':
    try:main()
    except Exception as ex:
        if OUT.is_dir():(OUT/'failure.json').write_text(json.dumps({'status':'FAILED_NO_ACCEPTANCE','error':str(ex),'checks':h.C},indent=2)+'\n')
        raise

