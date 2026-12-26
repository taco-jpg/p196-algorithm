#!/usr/bin/env python3
"""Adopt exact551 and assess only two original standalone passes from actual549."""
from pathlib import Path
import hashlib,importlib.util,json
P=Path('/workspace/scratch/ffba608bf883/p196-runtime')
HELPER=P/'root42/original40_acceptance531_candidate/assess_original531.py'
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(HELPER.read_bytes())=='f719f5dd9b4c321d64e447c5a31771355e919d108000745e76396b61e4f250f8'
spec=importlib.util.spec_from_file_location('original_evidence_data_helpers',HELPER)
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
PRIOR=h.B/'accepted551_original_annex';OUT=h.B/'accepted553_original_annex_v2'
CORE_SHA='ed909d0f5be2e895427d04cbc3ba85cd7cb6a10337596f57d49b0ec9904899c0'
REVIEW_SHA='bd56089a42ac736dcf4edad86155ea660d9c1cf8db47a964f893b2a381630544'
EXECUTION_CORE_SHA='f1bae2dd79712b6414865064ef3a74d7c3b75026caf285acc82b0ad11da8f728'
TARGETS=[
 {'root':'phase31_ten_preimage_b1d50','module':h.P+'RootEightPhaseThirtyOneTenPreimage',
  'source_sha256':'b1d679fbd5a55330513fe015f527064e7fb9637c2eb3cbb085079fbaf0aebb62',
  'object_sha256':'21f66e79026604c9accea73d3c9a047a31e2d8f65a0af1d8e594b614a55ccdb1',
  'receipt_sha256':'f3ad48beb5563d4a2dcc1da13ce4369a42b1de3692d697126477a730f5a8445a',
  'result_sha256':'7ed222784811f5de3707edbc93f535f88f7aecab2320683af1114c6096cae870',
  'context_sha256':'04787f362978527823638cc7bbd85f1c5e4e46a9ebd9d40ac445030277283e3b',
  'status':'PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_THREE_IN_MODULE_AXIOM_AUDITS','audits':3},
 {'root':'phase40_head_exclusion50','module':h.P+'RootEightPhaseFortyHeadExclusion',
  'source_sha256':'55c350912c783269ed9e63c01f4543adffdbfaab8a59d3873408a85559159bf7',
  'object_sha256':'8d7f04234e8811d37d43c221ba1d2019422721d7d1738f59544e593b741fb33c',
  'receipt_sha256':'4c85db11acef394c80fb207f8db8b8351e10e7fb0632719d6339455f87915f1c',
  'result_sha256':'669fe2e6bd75f81b9adce824dd8bed2a93c2f3e9e7b6a868d5cbfe9b924f2417',
  'context_sha256':'ac0e051f5ca9a22a171eb8dc47f56fbb8f31cf281f269fcaacb29e5b7ee1aac1',
  'status':'PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_FIVE_IN_MODULE_AXIOM_AUDITS','audits':5}]
def prior(name,sha):
    raw=(PRIOR/name).read_bytes();h.ck('exact adopted551 '+name,H(raw)==sha);return json.loads(raw)
def main():
    h.ck('fresh553 output',not OUT.exists());OUT.mkdir()
    history={}
    for history_name,history_path,history_sha in [('assess_original553_v1.py',h.B/'source_repairs50/assess_original553.py','86da760768fcdcd99a846a28d0bb238039395d844666019dc8bfc3a33b1f89b1'),('failure_v1.json',h.B/'accepted553_original_annex/failure.json','00dc97ef5f806975077e6575507b94d89c70663e237ba056e5669272e38313e2')]:
        raw=history_path.read_bytes();h.ck('exact prior assessor failure '+history_name,H(raw)==history_sha)
        destination=OUT/'history'/history_name;destination.parent.mkdir(exist_ok=True);destination.write_bytes(raw)
        history[history_name]={'path':str(destination),'bytes':len(raw),'sha256':H(raw)}
    core=prior('core551.json',CORE_SHA);review=prior('review.json',REVIEW_SHA)
    h.ck('adopted551 PASS',core['accepted_count']==len(core['pairs'])==551 and review['status']=='PASS_ORIGINAL_EVIDENCE_ONLY')
    rich=prior('accepted551.json',review['outputs']['accepted551.json']['sha256'])
    origins=prior('accepted551_origins.json',review['outputs']['accepted551_origins.json']['sha256'])
    h.ck('ordered551 rich identity',[h.pair(x) for x in rich]==core['pairs'] and len(origins)==551)
    execution_core=h.js(h.B/'accepted549_original_annex/core549.json',EXECUTION_CORE_SHA)
    h.ck('actual549 exact prefix',execution_core['accepted_count']==len(execution_core['pairs'])==549 and execution_core['pairs']==core['pairs'][:549])
    execution_by={x['module']:x for x in execution_core['pairs']}
    by={x['module']:x for x in core['pairs']};new_rows=[];results=[]
    for target in TARGETS:
        root=h.B/target['root'];m=target['module'];ss=target['source_sha256'];os=target['object_sha256'];rs=target['receipt_sha256']
        result=h.js(root/'original_result.json',target['result_sha256']);context=result['accepted_context']
        actual_context=h.js(root/'accepted_context.json',target['context_sha256'])
        h.ck('original actual549 context exact '+m,context==actual_context)
        h.ck('original source/object/receipt identity '+m,all(result[k]==target[k] for k in ('module','source_sha256','object_sha256','receipt_sha256')))
        h.ck('original in-module audit count/status '+m,result['status']==target['status'] and result['separate_imported_audit_claimed'] is False and result['p196_decided'] is False and len(result['axioms'])==target['audits'])
        h.ck('same actual549 dependency context '+m,context['count']==549 and context['accepted_core_sha256']==EXECUTION_CORE_SHA and context['accepted_compilations']==context['accepted_replays']==0 and context['audit_kind']=='ORIGINAL_IN_MODULE_AXIOM_AUDIT' and context['source_sha256']==ss and context['one_native_attempt_only'] is True)
        r,text,source,obj=h.builder(root,m,ss,os,result['receipt'],rs,list(result['axioms']),True)
        direct=h.imports(text)
        h.ck('exact original import closure '+m,h.closure(direct,execution_by)==context['closure'])
        h.ck('same original audit results '+m,r['axioms']==result['axioms'])
        h.ck('new original module not previously accepted '+m,m not in by and all(x['module']!=m for x in new_rows))
        row={'module':m,'source_sha256':ss,'object_sha256':os,'imports':direct};new_rows.append(row);results.append(result)
        authority={'receipt':result['receipt'],'receipt_sha256':rs,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT','endpoints':list(result['axioms']),'axioms':result['axioms'],'separate_imported_audit_claimed':False,'original_result_sha256':target['result_sha256'],'actual_execution_accepted_count':549,'actual_execution_core_sha256':EXECUTION_CORE_SHA}
        rich.append(row|{'source_relative':h.rel(m,'.lean'),'object_relative':h.rel(m,'.olean'),'acceptance_authority':authority})
        origins.append(row|{'root':str(root),'source':str(source),'object':str(obj),'receipt':result['receipt'],'receipt_sha256':rs,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT'})
    pairs=core['pairs']+new_rows
    h.ck('exact553 ordered extension',len(pairs)==553 and pairs[:551]==core['pairs'] and pairs[551:]==new_rows and len({x['module'] for x in pairs})==553)
    h.ck('exact ordered553 rich/origin identities',[h.pair(x) for x in rich]==pairs and [{k:x[k] for k in ('module','source_sha256','object_sha256')} for x in origins]==[{k:x[k] for k in ('module','source_sha256','object_sha256')} for x in pairs])
    partial=prior('original544_partial_receipt_exact.json','0df87deab6c9e0f95e039dfa4ab1549e6d6d6e090c60c2e742b3b9270fc696e9')
    h.ck('incomplete original544 status preserved',partial['status']=='INCOMPLETE' and review['whole_original544_gate_passed'] is False and review['recorded_failed_modules']==2 and review['recorded_incomplete_modules']==1 and review['requested_targets_without_recorded_row']==26)
    h.ck('original544 plan unchanged',H((h.B/'continuation544/plan.json').read_bytes())=='16a730909c71561b080f344ec1a634bb73e053c4d50026c1bffc1cc29a16e73c')
    h.ck('new subjects outside original544 recorded outcomes',all(x['module'] not in {r['module'] for r in partial['targets']} for x in new_rows))
    h.OUT=OUT;outputs={}
    values=[('core553.json',{'schema':'p196-accepted553-core/v1','accepted_count':553,'previous_accepted_count':551,'previous_core_sha256':CORE_SHA,'original544_whole_gate_passed':False,'new_original_standalone_receipt_sha256':[x['receipt_sha256'] for x in TARGETS],'pairs':pairs}),('accepted553.json',rich),('accepted553_origins.json',origins),('new_original_passes.json',results),('checks.json',h.C),('evidence_index.json',list(h.E.values()))]
    for name,value in values:outputs[name]=h.save(name,value)
    report=h.save('review.json',{'status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':553,'adopted551_review_sha256':REVIEW_SHA,'prior551_assessment_rerun':False,'new_original_standalone_passes':2,'new_in_module_axiom_audits':8,'separate_imported_audit_claimed':False,'actual_execution_accepted_count':549,'actual_execution_core_sha256':EXECUTION_CORE_SHA,'original544_plan_sha256':'16a730909c71561b080f344ec1a634bb73e053c4d50026c1bffc1cc29a16e73c','original544_gate_status':'INCOMPLETE','original544_whole_gate_passed':False,'original544_partial_snapshot_sha256':'0df87deab6c9e0f95e039dfa4ab1549e6d6d6e090c60c2e742b3b9270fc696e9','unrelated_original_failures_preserved':True,'prior_failed_sources_accepted':False,'no_artificial_intermediate552':True,'prior_assessor_failure':'LEGACY_ORIGIN_IMPORTS_KEY_ABSENT_BEFORE_ANY_CORE_OUTPUT','assessor_history':history,'proof_calls':0,'archive_calls':0,'original_mutations':0,'checks_passed':len(h.C),'outputs':outputs,'validator_sha256':H(Path(__file__).read_bytes())})
    print(json.dumps({'status':'PASS','accepted_count':553,'checks':len(h.C),'review':report,'core':outputs['core553.json']}))
if __name__=='__main__':
    try:main()
    except Exception as ex:
        if OUT.is_dir():(OUT/'failure.json').write_text(json.dumps({'status':'FAILED_NO_ACCEPTANCE','error':str(ex),'checks':h.C},indent=2)+'\n')
        raise
