#!/usr/bin/env python3
"""Adopt exact554; assess only original2b73 from actual554. No proof execution."""
from pathlib import Path
import hashlib,importlib.util,json
P=Path('/workspace/scratch/ffba608bf883/p196-runtime')
HELPER=P/'root42/original40_acceptance531_candidate/assess_original531.py'
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(HELPER.read_bytes())=='f719f5dd9b4c321d64e447c5a31771355e919d108000745e76396b61e4f250f8'
spec=importlib.util.spec_from_file_location('original_evidence_data_helpers',HELPER)
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
PRIOR=h.B/'accepted554_original_annex';OUT=h.B/'accepted555_original_annex'
ROOT=h.B/'phase41_45_complete50';M=h.P+'RootEightPhaseFortyOneFortyFiveComplete'
SS='2b73fead3e2ad3df0fc840aaea400f5d75317b6705c981d39a4d4cbcd048ddda'
OS='d43ef7fbf502353228260d8cabf8f34b3bab1cd80d33f2b9398664983e824df9'
RS='48bd7f65c9640c2239681b3c9b1c94cb54d4603a65e4ed7136e5058ae41ac3d7'
RESULT_SHA='2eec9f24c37c36987ac17e1b843b597065fa20f7c4fb01ef8d833793daed663a'
CONTEXT_SHA='e7e788e04d65587f0dcf8f3bcde903f4f4a3fc347015eeade2ad5c713b8511dc'
CORE_SHA='4bc3e022f721a672ff32ecd18ddf142aa220b9eb2c43c4763da5308124facd0b'
REVIEW_SHA='0ea411b29d839d2dd8bd1d77f90e63ba33900bf690e85d406ac0b875f3d8da2e'
EXPECTED_ENDPOINTS=['UniformCapLeftTailDynamics.PhaseFortyOneFortyFiveComplete.'+s for s in
 ['phase41_ten_aligned','phase42_two_prefix','phase43_four_aligned','phase44_eight_prefix','phase45_sixteen_consumed','returning_phase41_fortyfive_complete']]
def prior(name,sha):
    raw=(PRIOR/name).read_bytes();h.ck('exact adopted554 '+name,H(raw)==sha);return json.loads(raw)
def main():
    h.ck('fresh555 output',not OUT.exists());OUT.mkdir()
    core=prior('core554.json',CORE_SHA);review=prior('review.json',REVIEW_SHA)
    h.ck('adopted554 PASS',core['accepted_count']==len(core['pairs'])==554 and review['status']=='PASS_ORIGINAL_EVIDENCE_ONLY')
    rich=prior('accepted554.json',review['outputs']['accepted554.json']['sha256'])
    origins=prior('accepted554_origins.json',review['outputs']['accepted554_origins.json']['sha256'])
    h.ck('ordered554 rich identity',[h.pair(x) for x in rich]==core['pairs'] and len(origins)==554)
    origin_identity=lambda rows:[{k:r[k] for k in ('module','source_sha256','object_sha256')} for r in rows]
    h.ck('ordered554 origin identity',origin_identity(origins)==origin_identity(core['pairs']))
    result=h.js(ROOT/'original_result.json',RESULT_SHA);context=result['accepted_context']
    h.ck('native actual554 context exact',h.js(ROOT/'accepted_context.json',CONTEXT_SHA)==context)
    h.ck('original source/object/receipt identity',result['module']==M and result['source_sha256']==SS and result['object_sha256']==OS and result['receipt_sha256']==RS)
    h.ck('six actual in-module audits only',result['status']=='PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_6_IN_MODULE_AXIOM_AUDITS' and list(result['axioms'])==EXPECTED_ENDPOINTS and result['separate_imported_audit_claimed'] is False and result['p196_decided'] is False)
    h.ck('original execution context no accepted replay',context['count']==554 and context['accepted_core_sha256']==CORE_SHA and context['accepted_compilations']==context['accepted_replays']==0 and context['audit_kind']=='ORIGINAL_IN_MODULE_AXIOM_AUDIT' and context['source_sha256']==SS and context['one_native_attempt_only'] is True)
    r,text,source,obj=h.builder(ROOT,M,SS,OS,result['receipt'],RS,EXPECTED_ENDPOINTS,True)
    direct=h.imports(text)
    h.ck('exact actual554 import closure',h.closure(direct,{x['module']:x for x in core['pairs']})==context['closure'])
    h.ck('same actual audit results',r['axioms']==result['axioms'])
    h.ck('new module absent from554',all(x['module']!=M for x in core['pairs']))
    new={'module':M,'source_sha256':SS,'object_sha256':OS,'imports':direct};pairs=core['pairs']+[new]
    h.ck('exact555 ordered extension',len(pairs)==555 and pairs[:554]==core['pairs'] and sum(x['module']==M for x in pairs)==1)
    h.ck('adopted interrupted544 authority retained',review['original544_gate_status']=='INCOMPLETE' and review['original544_whole_gate_passed'] is False)
    h.ck('fixed544 plan unchanged',H((h.B/'continuation544/plan.json').read_bytes())=='16a730909c71561b080f344ec1a634bb73e053c4d50026c1bffc1cc29a16e73c')
    authority={'receipt':result['receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT','endpoints':EXPECTED_ENDPOINTS,'axioms':result['axioms'],'separate_imported_audit_claimed':False,'original_result_sha256':RESULT_SHA,'actual_execution_accepted_count':554,'actual_execution_core_sha256':CORE_SHA}
    rich.append(new|{'source_relative':h.rel(M,'.lean'),'object_relative':h.rel(M,'.olean'),'acceptance_authority':authority})
    origins.append(new|{'root':str(ROOT),'source':str(source),'object':str(obj),'receipt':result['receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT'})
    h.ck('exact rich/origin extension',[h.pair(x) for x in rich]==pairs and origin_identity(origins)==origin_identity(pairs))
    h.OUT=OUT;outputs={}
    values=[('core555.json',{'schema':'p196-accepted555-core/v1','accepted_count':555,'previous_accepted_count':554,'previous_core_sha256':CORE_SHA,'original544_whole_gate_passed':False,'new_original_standalone_receipt_sha256':RS,'pairs':pairs}),('accepted555.json',rich),('accepted555_origins.json',origins),('new_original_pass.json',result),('checks.json',h.C),('evidence_index.json',list(h.E.values()))]
    for name,value in values:outputs[name]=h.save(name,value)
    report=h.save('review.json',{'status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':555,'adopted554_review_sha256':REVIEW_SHA,'prior554_assessment_rerun':False,'new_original_standalone_passes':1,'new_in_module_axiom_audits':6,'separate_imported_audit_claimed':False,'actual_execution_accepted_count':554,'actual_execution_core_sha256':CORE_SHA,'original544_gate_status':'INCOMPLETE','original544_whole_gate_passed':False,'original544_plan_unchanged':True,'unrelated_original_failures_preserved':True,'proof_calls':0,'archive_calls':0,'original_mutations':0,'checks_passed':len(h.C),'outputs':outputs,'validator_sha256':H(Path(__file__).read_bytes())})
    print(json.dumps({'status':'PASS','accepted_count':555,'checks':len(h.C),'review':report,'core':outputs['core555.json']}))
if __name__=='__main__':
    try:main()
    except Exception as ex:
        if OUT.is_dir():(OUT/'failure.json').write_text(json.dumps({'status':'FAILED_NO_ACCEPTANCE','error':str(ex),'checks':h.C},indent=2)+'\n')
        raise

