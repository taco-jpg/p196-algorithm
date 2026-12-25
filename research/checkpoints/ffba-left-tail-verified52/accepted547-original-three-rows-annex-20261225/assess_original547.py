#!/usr/bin/env python3
"""Adopt exact546 and assess only the original SeventeenThreeRows1b20 evidence."""
from pathlib import Path
import hashlib,importlib.util,json
P=Path('/workspace/scratch/ffba608bf883/p196-runtime')
HELPER=P/'root42/original40_acceptance531_candidate/assess_original531.py'
H=lambda b:hashlib.sha256(b).hexdigest()
assert H(HELPER.read_bytes())=='f719f5dd9b4c321d64e447c5a31771355e919d108000745e76396b61e4f250f8'
spec=importlib.util.spec_from_file_location('original_evidence_data_helpers',HELPER)
h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
PRIOR=h.B/'accepted546_original_annex';OUT=h.B/'accepted547_original_annex'
ROOT=h.B/'seventeen_three_rows48';M=h.P+'RootEightPhaseTwentyThreeSeventeenThreeRows'
SS='1b20fb4ae2a2dc18d6aa0e648a214147c9c1f4b349d3bac51a27ce5aa9b2935d'
OS='f0b977ec95da43aa9c47f14ab4a39772781f32b5df122727d7da5574b6d0dbc7'
RS='5568b4c44f9c936b9ab18663e6d1344ca8fb76c51b22aa57ffc48663b585708d'
RESULT_SHA='ed9bc21881e41b1f63026c660721c1aa3b209d1adc2c018941d1d17c399acac8'
CORE_SHA='bdd9c6d539776010957f2b3605ed8f2f4fdd42ef66c3ce9c7df2766e9988b12e'
REVIEW_SHA='6082e34078770fb99bcb1100f0f10f602cc715288580423e0722f84839e107bc'
def prior(name,sha):
    b=(PRIOR/name).read_bytes();h.ck('exact adopted546 '+name,H(b)==sha);return json.loads(b)
def main():
    h.ck('fresh547 output',not OUT.exists());OUT.mkdir()
    core=prior('core546.json',CORE_SHA);review=prior('review.json',REVIEW_SHA)
    h.ck('adopted546 PASS',core['accepted_count']==len(core['pairs'])==546 and review['status']=='PASS_ORIGINAL_EVIDENCE_ONLY')
    rich=prior('accepted546.json',review['outputs']['accepted546.json']['sha256'])
    origins=prior('accepted546_origins.json',review['outputs']['accepted546_origins.json']['sha256'])
    h.ck('ordered546 rich identity',[h.pair(x) for x in rich]==core['pairs'] and len(origins)==546)
    result=h.js(ROOT/'original_result.json',RESULT_SHA);c=result['accepted_context']
    actual_context=h.js(ROOT/'accepted_context.json','ac58bdd155076cc061ee39ff3b181efc1261c09a8075fb2ad01886a2f97c91ea')
    h.ck('original native546 context exact',actual_context==c)
    h.ck('exact SeventeenThreeRows original identity',result['module']==M and result['source_sha256']==SS and result['object_sha256']==OS and result['receipt_sha256']==RS)
    h.ck('two original in-module audits only',result['status']=='PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_TWO_IN_MODULE_AXIOM_AUDITS' and result['separate_imported_audit_claimed'] is False and result['p196_decided'] is False and len(result['axioms'])==2)
    h.ck('same actual546 dependency context',c['count']==546 and c['accepted_core_sha256']=='bdd9c6d539776010957f2b3605ed8f2f4fdd42ef66c3ce9c7df2766e9988b12e' and c['accepted_compilations']==c['accepted_replays']==0 and c['audit_kind']=='ORIGINAL_IN_MODULE_AXIOM_AUDIT' and c['source_sha256']==SS and c['one_native_attempt_only'] is True)
    by={x['module']:x for x in core['pairs']}
    r,s,source,obj=h.builder(ROOT,M,SS,OS,result['receipt'],RS,list(result['axioms']),True)
    direct=h.imports(s)
    execution_core=core
    execution_by={x['module']:x for x in execution_core['pairs']}
    h.ck('exact original import closure',h.closure(direct,execution_by)==c['closure'])
    h.ck('same original audit results',r['axioms']==result['axioms'])
    h.ck('new module not previously accepted',M not in by)
    new={'module':M,'source_sha256':SS,'object_sha256':OS,'imports':direct};pairs=core['pairs']+[new]
    h.ck('exact547 ordered extension',len(pairs)==547 and pairs[:546]==core['pairs'] and sum(x['module']==M for x in pairs)==1)
    h.ck('only qualified SeventeenThreeRows source accepted',[x for x in pairs if x['module']==M]==[new])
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
    for name,value in [('core547.json',{'schema':'p196-accepted547-core/v1','accepted_count':547,'previous_accepted_count':546,'previous_core_sha256':CORE_SHA,'original535_whole_gate_passed':False,'new_original_standalone_receipt_sha256':RS,'pairs':pairs}),('accepted547.json',rich),('accepted547_origins.json',origins),('new_original_pass.json',result),('checks.json',h.C),('evidence_index.json',list(h.E.values()))]:outputs[name]=h.save(name,value)
    report=h.save('review.json',{'status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':547,'adopted546_review_sha256':REVIEW_SHA,'prior546_assessment_rerun':False,'new_original_standalone_passes':1,'new_in_module_axiom_audits':2,'separate_imported_audit_claimed':False,'qualified1b20_source_included':True,'actual_execution_accepted_count':546,'original538_plan_sha256':'a6189c40c0378eace977c0e16c704c6e766d8e7bf25ca4ba18b24f719ae01cd9','original538_whole_gate_passed':False,'unrelated_original538_failures_preserved':True,'fixed544_plan_unchanged':True,'prior_failed_sources_accepted':False,'original535_whole_gate_passed':False,'proof_calls':0,'archive_calls':0,'original_mutations':0,'checks_passed':len(h.C),'outputs':outputs,'validator_sha256':H(Path(__file__).read_bytes())})
    print(json.dumps({'status':'PASS','accepted_count':547,'checks':len(h.C),'review':report,'core':outputs['core547.json']}))
if __name__=='__main__':
    try:main()
    except Exception as ex:
        if OUT.is_dir():(OUT/'failure.json').write_text(json.dumps({'status':'FAILED_NO_ACCEPTANCE','error':str(ex),'checks':h.C},indent=2)+'\n')
        raise
