#!/usr/bin/env python3
"""Adopt exact547 and assess only the original Phase33TwelveSources49c1 evidence."""
from pathlib import Path
import hashlib,importlib.util,json
P=Path('/workspace/scratch/ffba608bf883/p196-runtime')
HELPER=P/'root42/original40_acceptance531_candidate/assess_original531.py'
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(HELPER.read_bytes())=='f719f5dd9b4c321d64e447c5a31771355e919d108000745e76396b61e4f250f8'
spec=importlib.util.spec_from_file_location('original_evidence_data_helpers',HELPER)
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
PRIOR=h.B/'accepted547_original_annex';OUT=h.B/'accepted548_original_annex'
ROOT=h.B/'phase33_twelve_sources48';M=h.P+'RootEightPhaseThirtyThreeTwelveSources'
SS='49c1b72810255d1bdca3384c32824b9c942e30850041e6e46573479a111f9169'
OS='ecc217b4d15b6fdc32f7e42d0266a1bdd3fb94f1b72fce12b176c1e6eeed4365'
RS='8283043688337016a572a7e149ea775ec62a2a75cd1f8f578bb2360641a640e7'
RESULT_SHA='3a18baadcefd41c06ff78f2e6b304a4c211bbd0560e596266d3fc47f9d99d886'
CORE_SHA='18ceeeb386eba4520d7fa34506dd705b9bac38df364e1ae29b5d383a87e581b6'
REVIEW_SHA='39c4957cfc82cb77a5223edeeb461439cb3ab0a87a194e189b1d36c4c25ab8d8'
def prior(name,sha):
    b=(PRIOR/name).read_bytes();h.ck('exact adopted547 '+name,H(b)==sha);return json.loads(b)
def main():
    h.ck('fresh548 output',not OUT.exists());OUT.mkdir()
    core=prior('core547.json',CORE_SHA);review=prior('review.json',REVIEW_SHA)
    h.ck('adopted547 PASS',core['accepted_count']==len(core['pairs'])==547 and review['status']=='PASS_ORIGINAL_EVIDENCE_ONLY')
    rich=prior('accepted547.json',review['outputs']['accepted547.json']['sha256'])
    origins=prior('accepted547_origins.json',review['outputs']['accepted547_origins.json']['sha256'])
    h.ck('ordered547 rich identity',[h.pair(x) for x in rich]==core['pairs'] and len(origins)==547)
    result=h.js(ROOT/'original_result.json',RESULT_SHA);c=result['accepted_context']
    actual_context=h.js(ROOT/'accepted_context.json','723131830ff69c26d125fcec94dc64406da55a8ea89000e5e293de76dce6061e')
    h.ck('original native546 context exact',actual_context==c)
    h.ck('exact Phase33TwelveSources original identity',result['module']==M and result['source_sha256']==SS and result['object_sha256']==OS and result['receipt_sha256']==RS)
    h.ck('three original in-module audits only',result['status']=='PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_THREE_IN_MODULE_AXIOM_AUDITS' and result['separate_imported_audit_claimed'] is False and result['p196_decided'] is False and len(result['axioms'])==3)
    h.ck('same actual546 dependency context',c['count']==546 and c['accepted_core_sha256']=='bdd9c6d539776010957f2b3605ed8f2f4fdd42ef66c3ce9c7df2766e9988b12e' and c['accepted_compilations']==c['accepted_replays']==0 and c['audit_kind']=='ORIGINAL_IN_MODULE_AXIOM_AUDIT' and c['source_sha256']==SS and c['one_native_attempt_only'] is True)
    by={x['module']:x for x in core['pairs']}
    r,s,source,obj=h.builder(ROOT,M,SS,OS,result['receipt'],RS,list(result['axioms']),True)
    direct=h.imports(s)
    execution_core=h.js(h.B/'accepted546_original_annex/core546.json','bdd9c6d539776010957f2b3605ed8f2f4fdd42ef66c3ce9c7df2766e9988b12e')
    h.ck('actual546 prefix unchanged inside547',execution_core['pairs']==core['pairs'][:546])
    execution_by={x['module']:x for x in execution_core['pairs']}
    h.ck('exact original import closure',h.closure(direct,execution_by)==c['closure'])
    h.ck('same original audit results',r['axioms']==result['axioms'])
    h.ck('new module not previously accepted',M not in by)
    new={'module':M,'source_sha256':SS,'object_sha256':OS,'imports':direct};pairs=core['pairs']+[new]
    h.ck('exact548 ordered extension',len(pairs)==548 and pairs[:547]==core['pairs'] and sum(x['module']==M for x in pairs)==1)
    h.ck('only qualified Phase33TwelveSources source accepted',[x for x in pairs if x['module']==M]==[new])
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
    for name,value in [('core548.json',{'schema':'p196-accepted548-core/v1','accepted_count':548,'previous_accepted_count':547,'previous_core_sha256':CORE_SHA,'original535_whole_gate_passed':False,'new_original_standalone_receipt_sha256':RS,'pairs':pairs}),('accepted548.json',rich),('accepted548_origins.json',origins),('new_original_pass.json',result),('checks.json',h.C),('evidence_index.json',list(h.E.values()))]:outputs[name]=h.save(name,value)
    report=h.save('review.json',{'status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':548,'adopted547_review_sha256':REVIEW_SHA,'prior547_assessment_rerun':False,'new_original_standalone_passes':1,'new_in_module_axiom_audits':3,'separate_imported_audit_claimed':False,'qualified49c1_source_included':True,'actual_execution_accepted_count':546,'original538_plan_sha256':'a6189c40c0378eace977c0e16c704c6e766d8e7bf25ca4ba18b24f719ae01cd9','original538_whole_gate_passed':False,'unrelated_original538_failures_preserved':True,'fixed544_plan_unchanged':True,'prior_failed_sources_accepted':False,'original535_whole_gate_passed':False,'proof_calls':0,'archive_calls':0,'original_mutations':0,'checks_passed':len(h.C),'outputs':outputs,'validator_sha256':H(Path(__file__).read_bytes())})
    print(json.dumps({'status':'PASS','accepted_count':548,'checks':len(h.C),'review':report,'core':outputs['core548.json']}))
if __name__=='__main__':
    try:main()
    except Exception as ex:
        if OUT.is_dir():(OUT/'failure.json').write_text(json.dumps({'status':'FAILED_NO_ACCEPTANCE','error':str(ex),'checks':h.C},indent=2)+'\n')
        raise
