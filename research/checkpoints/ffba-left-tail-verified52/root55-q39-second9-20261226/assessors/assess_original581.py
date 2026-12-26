#!/usr/bin/env python3
"""One original-result annex; no proof execution or previous assessment rerun."""
import json
SPEC=json.loads('{"next_count":581,"root":"/workspace/library-files/.p196-ffba-runtime39-private/second_nine_unified_nat_repaired_55","module":"P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeSecondNineSources","source_sha256":"54b5b08c23a2ad9ed90849db735c10a12cebc1e8bdf58040badc2432322ba564","object_sha256":"dbf288fea3f5ec89ff197a367516c420206f642f444f432200d0e44caa2d7eb5","receipt_sha256":"772a4968781b66e307b571f895aa0345aea6b86ef0809e74f6d477af5fd5240c","result_sha256":"ee443dbb00f661df9d684add0c5a60f7be3ec49c0bec8810482c0834837a79d7","context_sha256":"c5e6cce6eb98c0d9dcef2f1890a8cc94b17362f47cd60856e63ed37945977500","original_status":"PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_2_IN_MODULE_AXIOM_AUDITS","endpoints":["UniformCapLeftTailDynamics.PhaseThirtyThreeSecondNineSources.returning_phase12_two_second9_joined_words","UniformCapLeftTailDynamics.PhaseThirtyThreeSecondNineSources.returning_phase12_two_second9_consequences"],"audit_count":2,"actual_count":580,"actual_core_sha256":"dce19637a90aaf8c549e5485f772c1541a8ce3b091b9250849ce5f646e8ce8e0","prior_core_sha256":"dce19637a90aaf8c549e5485f772c1541a8ce3b091b9250849ce5f646e8ce8e0","prior_review_sha256":"4d6ad5947cb100f45d8792a4501044c67d1d171165bad9b69b8ecf51d423d283","prior_failures":[{"path":"/workspace/library-files/.p196-ffba-runtime39-private/second_nine_unified_aa2f_55/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseThirtyThreeSecondNineSources/20261226T022035472259Z/receipt.json","sha256":"7292f83e3c9c16b31fb501a61cf676faa28b2479faebac72466b688776d1cbad","source_sha256":"aa2f353015802800bc28d8a1aa33a4a73cc1ec9c1b969c3542acb34bd4fa9ad7","compile_exit":1},{"path":"/workspace/library-files/.p196-ffba-runtime39-private/second_nine_unified_repaired_55/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseThirtyThreeSecondNineSources/20261226T022849785162Z/receipt.json","sha256":"74908d7949e04cfe8752579a8d1b9800d8f8853f0633f866e0c5d65789d57e63","source_sha256":"52d05a1f501808cdb3a57369fd3dcf3e84c74098c70325c8749e8166212d4a3a","compile_exit":1}]}')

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

