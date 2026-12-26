#!/usr/bin/env python3
"""Adopt exact553; assess only original1585 from actual549. No proof execution."""
from pathlib import Path
import hashlib,importlib.util,json
P=Path('/workspace/scratch/ffba608bf883/p196-runtime')
HELPER=P/'root42/original40_acceptance531_candidate/assess_original531.py'
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(HELPER.read_bytes())=='f719f5dd9b4c321d64e447c5a31771355e919d108000745e76396b61e4f250f8'
spec=importlib.util.spec_from_file_location('original_evidence_data_helpers',HELPER)
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
PRIOR=h.B/'accepted553_original_annex_v2';OUT=h.B/'accepted554_original_annex'
ROOT=h.B/'phase33_twelve_preimage50';M=h.P+'RootEightPhaseThirtyThreeTwelvePreimage'
SS='1585e9600a9384974087d90c787d3196b584bd6b6f272ecd4b898b89bd9de3a4'
OS='b42e25428d03470cfa43118a0746d01e4e76339187b44e59149eb887efa322aa'
RS='a4d9e1973bf2a9257a46473269bedf4dd0b8649c7553fa868c9398f67f6cab98'
RESULT_SHA='5021be4cfcc6eaed4cd5b22dd206fbf07849aae27e37c6c6caf036e95381e685'
CONTEXT_SHA='3cfd94ab48622c5a77cbf7c46ee62d27cd5f3d326412445f1fd6dd41a68dc1c0'
CORE_SHA='5e738d4f774f1fa697e87e702649e1bb06c0e01e452f227774b13cb1035fb529'
REVIEW_SHA='f38aa5f537695a5276380198e5bfc5d80074cb1da451cad0ea0da574f9cc2292'
EXECUTION_CORE_SHA='f1bae2dd79712b6414865064ef3a74d7c3b75026caf285acc82b0ad11da8f728'
def prior(name,sha):
    raw=(PRIOR/name).read_bytes();h.ck('exact adopted553 '+name,H(raw)==sha);return json.loads(raw)
def main():
    h.ck('fresh554 output',not OUT.exists());OUT.mkdir()
    core=prior('core553.json',CORE_SHA);review=prior('review.json',REVIEW_SHA)
    h.ck('adopted553 PASS',core['accepted_count']==len(core['pairs'])==553 and review['status']=='PASS_ORIGINAL_EVIDENCE_ONLY')
    rich=prior('accepted553.json',review['outputs']['accepted553.json']['sha256'])
    origins=prior('accepted553_origins.json',review['outputs']['accepted553_origins.json']['sha256'])
    h.ck('ordered553 rich identity',[h.pair(x) for x in rich]==core['pairs'] and len(origins)==553)
    origin_identity=lambda rows:[{k:r[k] for k in ('module','source_sha256','object_sha256')} for r in rows]
    h.ck('ordered553 origin identity',origin_identity(origins)==origin_identity(core['pairs']))
    execution_core=h.js(h.B/'accepted549_original_annex/core549.json',EXECUTION_CORE_SHA)
    h.ck('original549 prefix exact',execution_core['accepted_count']==len(execution_core['pairs'])==549 and execution_core['pairs']==core['pairs'][:549])
    result=h.js(ROOT/'original_result.json',RESULT_SHA);context=result['accepted_context']
    h.ck('native actual549 context exact',h.js(ROOT/'accepted_context.json',CONTEXT_SHA)==context)
    h.ck('original source/object/receipt identity',result['module']==M and result['source_sha256']==SS and result['object_sha256']==OS and result['receipt_sha256']==RS)
    h.ck('three actual in-module audits only',result['status']=='PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_THREE_IN_MODULE_AXIOM_AUDITS' and len(result['axioms'])==3 and result['separate_imported_audit_claimed'] is False and result['p196_decided'] is False)
    h.ck('original execution context no accepted replay',context['count']==549 and context['accepted_core_sha256']==EXECUTION_CORE_SHA and context['accepted_compilations']==context['accepted_replays']==0 and context['audit_kind']=='ORIGINAL_IN_MODULE_AXIOM_AUDIT' and context['source_sha256']==SS and context['one_native_attempt_only'] is True)
    r,text,source,obj=h.builder(ROOT,M,SS,OS,result['receipt'],RS,list(result['axioms']),True)
    direct=h.imports(text)
    h.ck('exact actual549 import closure',h.closure(direct,{x['module']:x for x in execution_core['pairs']})==context['closure'])
    h.ck('same actual audit results',r['axioms']==result['axioms'])
    h.ck('new module absent from553',all(x['module']!=M for x in core['pairs']))
    new={'module':M,'source_sha256':SS,'object_sha256':OS,'imports':direct};pairs=core['pairs']+[new]
    h.ck('exact554 ordered extension',len(pairs)==554 and pairs[:553]==core['pairs'] and sum(x['module']==M for x in pairs)==1)
    h.ck('adopted interrupted544 authority retained',review['original544_gate_status']=='INCOMPLETE' and review['original544_whole_gate_passed'] is False and review['original544_partial_snapshot_sha256']=='0df87deab6c9e0f95e039dfa4ab1549e6d6d6e090c60c2e742b3b9270fc696e9')
    h.ck('fixed544 plan unchanged',H((h.B/'continuation544/plan.json').read_bytes())=='16a730909c71561b080f344ec1a634bb73e053c4d50026c1bffc1cc29a16e73c')
    authority={'receipt':result['receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT','endpoints':list(result['axioms']),'axioms':result['axioms'],'separate_imported_audit_claimed':False,'original_result_sha256':RESULT_SHA,'actual_execution_accepted_count':549,'actual_execution_core_sha256':EXECUTION_CORE_SHA}
    rich.append(new|{'source_relative':h.rel(M,'.lean'),'object_relative':h.rel(M,'.olean'),'acceptance_authority':authority})
    origins.append(new|{'root':str(ROOT),'source':str(source),'object':str(obj),'receipt':result['receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT'})
    h.ck('exact rich/origin extension',[h.pair(x) for x in rich]==pairs and origin_identity(origins)==origin_identity(pairs))
    h.OUT=OUT;outputs={}
    values=[('core554.json',{'schema':'p196-accepted554-core/v1','accepted_count':554,'previous_accepted_count':553,'previous_core_sha256':CORE_SHA,'original544_whole_gate_passed':False,'new_original_standalone_receipt_sha256':RS,'pairs':pairs}),('accepted554.json',rich),('accepted554_origins.json',origins),('new_original_pass.json',result),('checks.json',h.C),('evidence_index.json',list(h.E.values()))]
    for name,value in values:outputs[name]=h.save(name,value)
    report=h.save('review.json',{'status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':554,'adopted553_review_sha256':REVIEW_SHA,'prior553_assessment_rerun':False,'new_original_standalone_passes':1,'new_in_module_axiom_audits':3,'separate_imported_audit_claimed':False,'actual_execution_accepted_count':549,'actual_execution_core_sha256':EXECUTION_CORE_SHA,'original544_gate_status':'INCOMPLETE','original544_whole_gate_passed':False,'original544_plan_unchanged':True,'unrelated_original_failures_preserved':True,'proof_calls':0,'archive_calls':0,'original_mutations':0,'checks_passed':len(h.C),'outputs':outputs,'validator_sha256':H(Path(__file__).read_bytes())})
    print(json.dumps({'status':'PASS','accepted_count':554,'checks':len(h.C),'review':report,'core':outputs['core554.json']}))
if __name__=='__main__':
    try:main()
    except Exception as ex:
        if OUT.is_dir():(OUT/'failure.json').write_text(json.dumps({'status':'FAILED_NO_ACCEPTANCE','error':str(ex),'checks':h.C},indent=2)+'\n')
        raise
