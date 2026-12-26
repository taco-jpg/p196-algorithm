#!/usr/bin/env python3
"""One original-result annex; no proof execution or previous assessment rerun."""
import json
SPEC=json.loads("{\"next_count\":556,\"root\":\"/workspace/library-files/.p196-ffba-runtime39-private/late_rows_bec7_51\",\"module\":\"P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveLateHeadCorrelations\",\"source_sha256\":\"bec7ac4c2a1bddeecefcb037210cbdfac24fd9175653410dbdce5dc73fefb877\",\"object_sha256\":\"2094a78fb1b2e624da95b7c7c3cd86b866bfd342e1252c2075ff44ba240d6fbf\",\"receipt_sha256\":\"d6e905fa66a2fe9480c878ba9d75d1a7a0175c5a30ac62957e985c143ab879d1\",\"result_sha256\":\"34710126280233bf93143ff248b615d05546543c69efb95c4d73f5c47f6c2933\",\"context_sha256\":\"cd699fb2d8b2259c12b41812d3d1f33e110cd90a31a98c0d6bf4054e619b0f5b\",\"original_status\":\"PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_3_IN_MODULE_AXIOM_AUDITS\",\"endpoints\":[\"UniformCapLeftTailDynamics.ThirteenTwelveLateHeadCorrelations.aligned_one_residual_eight_late_rows\",\"UniformCapLeftTailDynamics.ThirteenTwelveLateHeadCorrelations.nine_rows_original_B_second\",\"UniformCapLeftTailDynamics.returning_phase10_twelve_one_late_head_correlations\"],\"audit_count\":3,\"actual_count\":554,\"actual_core_sha256\":\"4bc3e022f721a672ff32ecd18ddf142aa220b9eb2c43c4763da5308124facd0b\",\"prior_core_sha256\":\"9cd920ef6a99eae9fe63da3c2ecb2d840a327b06aaf6ca071111cfafcf3013c2\",\"prior_review_sha256\":\"afd0dec9df0635416a48ed0b7221cfb6fcd56ce6b00d3bfd04f0fe3a975725b7\",\"prior_failures\":[{\"path\":\"/workspace/library-files/.p196-ffba-runtime39-private/continuation544/lean/verification/P196_UniformCapLeftTailDynamics_RootEightThirteenTwelveLateHeadCorrelations/20261225T233347118349Z/receipt.json\",\"sha256\":\"fd5e642dc8d7591968f0474de8066000eda99a1fd1e18eeeb1cc28889d751936\",\"source_sha256\":\"cc9c6323c0e9a99a22395413f1ec383c043768df944f45152042237569dc8c8c\",\"compile_exit\":\"WALL_TIMEOUT_1200\"},{\"path\":\"/workspace/library-files/.p196-ffba-runtime39-private/late_rows353692_50/verification/P196_UniformCapLeftTailDynamics_RootEightThirteenTwelveLateHeadCorrelations/20261226T001227316179Z/receipt.json\",\"sha256\":\"f0849dcb115dbdbd6d939aba66050305db616f269f88f9a755262ee0418f5dae\",\"source_sha256\":\"353692ffbfc57acca1ec4a096ab9704107922462f1cff79341ef277f5b1aaa1c\",\"compile_exit\":-9}]}")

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

