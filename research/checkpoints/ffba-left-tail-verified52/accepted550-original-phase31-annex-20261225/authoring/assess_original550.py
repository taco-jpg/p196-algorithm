#!/usr/bin/env python3
"""Adopt exact549 and assess only the original ThirtyOneEightNineExclusionef92 evidence."""
from pathlib import Path
import hashlib,importlib.util,json
P=Path('/workspace/scratch/ffba608bf883/p196-runtime')
HELPER=P/'root42/original40_acceptance531_candidate/assess_original531.py'
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(HELPER.read_bytes())=='f719f5dd9b4c321d64e447c5a31771355e919d108000745e76396b61e4f250f8'
spec=importlib.util.spec_from_file_location('original_evidence_data_helpers',HELPER)
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
PRIOR=h.B/'accepted549_original_annex';OUT=h.B/'accepted550_original_annex'
ROOT=h.B/'phase31_eight_nine49';M=h.P+'RootEightPhaseThirtyOneEightNineExclusion'
SS='ef92dcd2dbcf92f13e64f92fc37a276b2a8574f71f22156d414329e658d1c6e3'
OS='c1c1f5d6a3be520fb0346333ec1949da8718cb4530116258a95f02a989c2f096'
RS='eae30ff19c528b386d6f4e8aabc52e88bf36521e6f6a6da6d862e91a89c9f8e3'
RESULT_SHA='26839af2dcc98a5d2c99de8a0ef1241174cb69432ae2eefc52c824111519cb3e'
CORE_SHA='f1bae2dd79712b6414865064ef3a74d7c3b75026caf285acc82b0ad11da8f728'
REVIEW_SHA='8e08171c065d1558dc5743530dd5ff42041a02f4cc9bb8895562a6b319525c05'
def prior(name,sha):
    b=(PRIOR/name).read_bytes();h.ck('exact adopted549 '+name,H(b)==sha);return json.loads(b)
def main():
    h.ck('fresh550 output',not OUT.exists());OUT.mkdir()
    core=prior('core549.json',CORE_SHA);review=prior('review.json',REVIEW_SHA)
    h.ck('adopted549 PASS',core['accepted_count']==len(core['pairs'])==549 and review['status']=='PASS_ORIGINAL_EVIDENCE_ONLY')
    rich=prior('accepted549.json',review['outputs']['accepted549.json']['sha256'])
    origins=prior('accepted549_origins.json',review['outputs']['accepted549_origins.json']['sha256'])
    h.ck('ordered549 rich identity',[h.pair(x) for x in rich]==core['pairs'] and len(origins)==549)
    result=h.js(ROOT/'original_result.json',RESULT_SHA);c=result['accepted_context']
    actual_context=h.js(ROOT/'accepted_context.json','684d2b2e15de35f7e29225a024578b655c595baab997c6b0344982ac1027f51a')
    h.ck('original native549 context exact',actual_context==c)
    h.ck('exact ThirtyOneEightNineExclusion original identity',result['module']==M and result['source_sha256']==SS and result['object_sha256']==OS and result['receipt_sha256']==RS)
    h.ck('three original in-module audits only',result['status']=='PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_THREE_IN_MODULE_AXIOM_AUDITS' and result['separate_imported_audit_claimed'] is False and result['p196_decided'] is False and len(result['axioms'])==3)
    h.ck('same actual549 dependency context',c['count']==549 and c['accepted_core_sha256']=='f1bae2dd79712b6414865064ef3a74d7c3b75026caf285acc82b0ad11da8f728' and c['accepted_compilations']==c['accepted_replays']==0 and c['audit_kind']=='ORIGINAL_IN_MODULE_AXIOM_AUDIT' and c['source_sha256']==SS and c['one_native_attempt_only'] is True)
    by={x['module']:x for x in core['pairs']}
    r,s,source,obj=h.builder(ROOT,M,SS,OS,result['receipt'],RS,list(result['axioms']),True)
    direct=h.imports(s)
    execution_core=core
    execution_by={x['module']:x for x in execution_core['pairs']}
    h.ck('exact original import closure',h.closure(direct,execution_by)==c['closure'])
    h.ck('same original audit results',r['axioms']==result['axioms'])
    h.ck('new module not previously accepted',M not in by)
    new={'module':M,'source_sha256':SS,'object_sha256':OS,'imports':direct};pairs=core['pairs']+[new]
    h.ck('exact550 ordered extension',len(pairs)==550 and pairs[:549]==core['pairs'] and sum(x['module']==M for x in pairs)==1)
    h.ck('only qualified ThirtyOneEightNineExclusion source accepted',[x for x in pairs if x['module']==M]==[new])
    h.ck('original535 plan untouched',H((h.B/'continuation535/plan.json').read_bytes())=='4d7f485e0f4c46655c7c22377cdcba0b4c75a504dc015d20553c4fa17115c120')
    h.ck('original535 failed outcome retained',H((h.B/'continuation535/new_target_gate/receipt.json').read_bytes())=='24d9011fed8563355fc610a82b4a58c28fd0440f01e129dd8907cc9c40deb09a')
    active=(h.B/'continuation538/plan.json').read_bytes()
    h.ck('original538 plan unchanged',H(active)=='a6189c40c0378eace977c0e16c704c6e766d8e7bf25ca4ba18b24f719ae01cd9')
    oldgate=h.js(h.B/'continuation538/new_target_gate/receipt.json','037fc0e998f9eb3c904435f4c666e41435ad63be6f2964d13e20d758bbdfd91a')
    h.ck('new subject outside original538',all(x['module']!=M for x in oldgate['targets']))
    h.ck('fixed544 plan unchanged',H((h.B/'continuation544/plan.json').read_bytes())=='16a730909c71561b080f344ec1a634bb73e053c4d50026c1bffc1cc29a16e73c')
    authority={'receipt':result['receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT','endpoints':list(result['axioms']),'axioms':result['axioms'],'separate_imported_audit_claimed':False,'original_result_sha256':RESULT_SHA}
    rich.append(new|{'source_relative':h.rel(M,'.lean'),'object_relative':h.rel(M,'.olean'),'acceptance_authority':authority})
    origins.append(new|{'root':str(ROOT),'source':str(source),'object':str(obj),'receipt':result['receipt'],'receipt_sha256':RS,'audit_kind':'ORIGINAL_IN_MODULE_AXIOM_AUDIT'})
    h.OUT=OUT;outputs={}
    for name,value in [('core550.json',{'schema':'p196-accepted550-core/v1','accepted_count':550,'previous_accepted_count':549,'previous_core_sha256':CORE_SHA,'original535_whole_gate_passed':False,'new_original_standalone_receipt_sha256':RS,'pairs':pairs}),('accepted550.json',rich),('accepted550_origins.json',origins),('new_original_pass.json',result),('checks.json',h.C),('evidence_index.json',list(h.E.values()))]:outputs[name]=h.save(name,value)
    report=h.save('review.json',{'status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':550,'adopted549_review_sha256':REVIEW_SHA,'prior549_assessment_rerun':False,'new_original_standalone_passes':1,'new_in_module_axiom_audits':3,'separate_imported_audit_claimed':False,'qualifiedef92_source_included':True,'actual_execution_accepted_count':549,'original538_plan_sha256':'a6189c40c0378eace977c0e16c704c6e766d8e7bf25ca4ba18b24f719ae01cd9','original538_whole_gate_passed':False,'unrelated_original538_failures_preserved':True,'fixed544_plan_unchanged':True,'prior_failed_sources_accepted':False,'original535_whole_gate_passed':False,'proof_calls':0,'archive_calls':0,'original_mutations':0,'checks_passed':len(h.C),'outputs':outputs,'validator_sha256':H(Path(__file__).read_bytes())})
    print(json.dumps({'status':'PASS','accepted_count':550,'checks':len(h.C),'review':report,'core':outputs['core550.json']}))
if __name__=='__main__':
    try:main()
    except Exception as ex:
        if OUT.is_dir():(OUT/'failure.json').write_text(json.dumps({'status':'FAILED_NO_ACCEPTANCE','error':str(ex),'checks':h.C},indent=2)+'\n')
        raise
