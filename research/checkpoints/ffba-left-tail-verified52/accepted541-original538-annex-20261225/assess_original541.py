#!/usr/bin/env python3
"""Adopt exact540 and assess only sealed original538 evidence; no proof calls."""
from pathlib import Path
import hashlib, importlib.util, json

P = Path('/workspace/scratch/ffba608bf883/p196-runtime')
B = Path('/workspace/library-files/.p196-ffba-runtime39-private')
HELPER = P/'root42/original40_acceptance531_candidate/assess_original531.py'
H = lambda raw: hashlib.sha256(raw).hexdigest()
assert H(HELPER.read_bytes()) == 'f719f5dd9b4c321d64e447c5a31771355e919d108000745e76396b61e4f250f8'
spec = importlib.util.spec_from_file_location('sealed_original_evidence_helpers', HELPER)
h = importlib.util.module_from_spec(spec)
spec.loader.exec_module(h)

PRIOR = P/'accepted540_original_annex'
OUT = B/'accepted541_original_annex'
W = B/'continuation538'
L = W/'lean'
CORE_SHA = '4b4b87559611616c2a0ed49fea284065e8059188c7881c9667552630864a3f67'
REVIEW_SHA = '2913041aac329c330d5bd4a46d8c750f0544280890cd59ba83a597598fe60549'
GATE_SHA = '037fc0e998f9eb3c904435f4c666e41435ad63be6f2964d13e20d758bbdfd91a'
PLAN_SHA = 'a6189c40c0378eace977c0e16c704c6e766d8e7bf25ca4ba18b24f719ae01cd9'
STAGING_SHA = '69249fefa6d1337f28c5a5462bbb4a7a9dddd4e78eb6ad5f0a683f7d4da5e4e5'
MANIFEST_SHA = 'e5e9f6a522931962b03f05c21d4d3dc42074b2acdb42051e6288a22da840e06a'
REGISTRY_SHA = '11103ae1c2ed1a82e0a09a6ac0948cd9a86896019c73443d17ef2d611391a47f'
EXECUTION_CORE_SHA = 'c4ff1f247c9084b3f157f628f730554469103832f85a9560057c949a5ac722ee'
PASS_MODULE = h.P+'RootEightPhaseSixThirteenTwelveFourthPullback'
PASS_SOURCE = '95fb75845d4a38ca8982bbd9b05ba2d196e2969ae0840c453118ff4db94109d5'
PASS_OBJECT = '9519b9743d165694c5fc5016b5561f984b638606086eaca9994c6dd7b654524b'
PASS_RECEIPT = 'd7edf87116b5eecb7076fe5c3b1d199ea0406a1243ca345161e0a921699e6061'
FAILED_MODULES = [h.P+'RootEightThirteenTwelveLateReverseFronts', h.P+'RootEightPhaseSixThirteenTwelveSixteenSources']

def prior(name, sha):
    p = PRIOR/name
    h.ck('canonical adopted540 metadata '+name, p.is_file() and not p.is_symlink() and '..' not in p.parts)
    raw = p.read_bytes()
    h.ck('exact adopted540 '+name, H(raw) == sha)
    return json.loads(raw)

def main():
    h.ck('fresh541 output', not OUT.exists())
    OUT.mkdir()
    h.OUT = OUT
    core = prior('core540.json', CORE_SHA)
    review = prior('review.json', REVIEW_SHA)
    h.ck('adopted540 PASS', core['accepted_count'] == len(core['pairs']) == 540 and review['status'] == 'PASS_ORIGINAL_EVIDENCE_ONLY')
    rich = prior('accepted540.json', review['outputs']['accepted540.json']['sha256'])
    origins = prior('accepted540_origins.json', review['outputs']['accepted540_origins.json']['sha256'])
    h.ck('ordered540 identity', [h.pair(x) for x in rich] == core['pairs'] and len(origins) == 540)
    prior_by = {r['module']:r for r in core['pairs']}
    h.ck('unique540', len(prior_by) == 540)

    plan = h.js(W/'plan.json', PLAN_SHA)
    gate = h.js(W/'new_target_gate/receipt.json', GATE_SHA)
    staging = h.js(W/'staging_receipt.json', STAGING_SHA)
    manifest = h.js(W/'evidence/source_cohort/source_manifest.json', MANIFEST_SHA)
    registry = h.js(W/'evidence/source_cohort/theorem_registry.json', REGISTRY_SHA)['NextAfter535Candidate']
    execution_core = h.js(W/'core538.json', EXECUTION_CORE_SHA)
    h.ck('actual frozen538 prefix retained in540', execution_core['accepted_count'] == len(execution_core['pairs']) == 538 and execution_core['pairs'] == core['pairs'][:538])
    h.ck('actual538 plan accepted order', plan['accepted_count'] == 538 and [h.pair(r) for r in plan['accepted']] == execution_core['pairs'])
    h.ck('actual staging provenance', staging['status'] == 'PASS_DATA_ONLY_STAGING' and staging['accepted_count'] == 538 and staging['core538_sha256'] == EXECUTION_CORE_SHA and staging['source_manifest_sha256'] == MANIFEST_SHA and staging['source_registry_sha256'] == REGISTRY_SHA)
    h.ck('exact plan and original receipt lineage', plan['intake_receipt_sha256'] == STAGING_SHA and gate['plan_sha256'] == PLAN_SHA and gate['intake_receipt_sha256'] == STAGING_SHA and gate['prior_gate_receipt_sha256'] == plan['prior_gate_receipt_sha256'])
    h.ck('original tool paths and hashes', plan['tools']['lean'] == h.LEAN and plan['tools']['checker'] == h.CHECKER and plan['tools']['lean_sha256'] == h.LEAN_SHA and plan['tools']['checker_sha256'] == h.CHECKER_SHA)
    h.ck('original trusted builder and protected body', plan['trusted_build_sha256'] == '28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00' and plan['baseline_gate_targets_source_sha256'] == 'a4b0550bfd41f64f97c300d95bde4ba87dd408915fb482bd75df43ab05b70059')
    h.ck('unchanged resource limits', plan['limits'] == {'address_space_bytes':8589934592,'cpu_seconds':1200,'lean_threads':1,'wall_seconds':1200})
    h.ck('original gate failed honestly', gate['status'] == 'FAILED_INDIVIDUAL_RESULTS_PRESERVED' and gate['p196_decided'] is False)
    h.ck('actual538 unchanged and zero accepted proof execution', gate['accepted_object_pairs_unchanged'] == 538 and gate['accepted_dependency_compilations_in_this_gate'] == gate['accepted_dependency_replays'] == 0)

    targets = manifest['targets']
    names = [t['module'] for t in targets]
    endpoints = [e for t in targets for e in t['endpoints']]
    h.ck('exact frozen36/79', plan['new_targets'] == targets and plan['new_modules'] == manifest['module_count'] == len(targets) == 36 and plan['new_endpoints'] == manifest['endpoint_count'] == len(endpoints) == 79)
    h.ck('registry exact and unique', registry['modules'] == names and registry['endpoints'] == endpoints and registry['endpoint_modules'] == {e:t['module'] for t in targets for e in t['endpoints']} and len(set(names)) == 36 and len(set(endpoints)) == 79)
    h.ck('targets distinct from adopted540', not(set(names) & set(prior_by)))
    h.ck('actual gate selection unchanged', gate['requested_new_modules'] == names and [r['module'] for r in gate['targets']] == names and gate['requested_endpoint_audits'] == 79)
    execution_by = {r['module']:r for r in execution_core['pairs']}
    passed, failures, blocked, remaining = [], [], [], []
    for target, row in zip(targets, gate['targets'], strict=True):
        m = target['module']
        h.ck('exact original target identity '+m, row['source_sha256'] == target['source_sha256'] and row['endpoints'] == target['endpoints'] and target['target_source_path'] == h.rel(m,'.lean'))
        missing = [i for i in target['imports'] if i.startswith('P196.') and i not in execution_by]
        if row['status'] == 'BLOCKED_MISSING_ACCEPTED_IMPORTS':
            h.ck('exact original blocked imports '+m, bool(missing) and row['missing_imports'] == missing and 'builder_receipt' not in row and 'object_sha256' not in row)
            blocked.append(row); remaining.append(target)
            continue
        h.ck('original attempt had accepted imports '+m, not missing)
        if row['status'] == 'FAILED_NOT_ACCEPTED':
            r, s, source, obj = h.builder(L,m,target['source_sha256'],None,row['builder_receipt'],row['builder_receipt_sha256'],target['endpoints'],False)
            h.ck('failed source imports match frozen manifest '+m, h.imports(s) == target['imports'] and len(s.encode()) == target['source_utf8_bytes'])
            h.ck('failed source excluded '+m, m not in prior_by and 'object_sha256' not in row)
            failures.append(row); remaining.append(target)
            continue
        h.ck('only qualified original PASS', row['status'] == 'PASSED' and m == PASS_MODULE and row['source_sha256'] == PASS_SOURCE and row['object_sha256'] == PASS_OBJECT and row['builder_receipt_sha256'] == PASS_RECEIPT)
        r, s, source, obj = h.builder(L,m,PASS_SOURCE,PASS_OBJECT,row['builder_receipt'],PASS_RECEIPT,target['endpoints'],True)
        h.ck('new original source exact bytes/imports', len(s.encode()) == target['source_utf8_bytes'] and h.imports(s) == target['imports'])
        closure = h.closure(target['imports'],execution_by)
        h.ck('new closure is within original538', all(i in execution_by for i in closure))
        audit = row['imported_endpoint_audit']
        stem = m.replace('.','_')+'_audit'
        ap = W/'new_target_gate'/(stem+'.lean')
        lp = W/'new_target_gate'/(stem+'.log')
        h.ck('same original imported audit command', audit['command'] == [h.LEAN,'-j1',str(ap)] and type(audit['exit_code']) is int and audit['exit_code'] == 0 and audit['error_class'] is None and audit['log'] == str(lp))
        h.ck('exact original imported endpoint audit source', h.pin(ap,None,True) == 'import '+m+'\n'+''.join('#print axioms '+e+'\n' for e in target['endpoints']))
        parsed = h.axioms(h.pin(lp,audit['log_sha256'],True))
        h.ck('all three original imported audits match same object', len(parsed) == len(target['endpoints']) == 3 and parsed == row['imported_endpoint_axioms'] == r['axioms'] and all(set(v)<=h.ALLOWED for v in parsed.values()))
        new = {'module':m,'source_sha256':PASS_SOURCE,'object_sha256':PASS_OBJECT,'imports':target['imports']}
        passed.append(new); execution_by[m] = new
        authority = {'receipt':row['builder_receipt'],'receipt_sha256':PASS_RECEIPT,'audit_kind':'ORIGINAL_SEPARATE_IMPORTED_ENDPOINT_AUDIT','endpoints':target['endpoints'],'axioms':parsed,'separate_imported_audit_claimed':True,'imported_audit':audit,'original_gate_sha256':GATE_SHA,'original_execution_accepted_count':538}
        rich.append(new|{'source_relative':h.rel(m,'.lean'),'object_relative':h.rel(m,'.olean'),'acceptance_authority':authority})
        origins.append(new|{'root':str(L),'source':str(source),'object':str(obj),'receipt':row['builder_receipt'],'receipt_sha256':PASS_RECEIPT,'audit_kind':'ORIGINAL_SEPARATE_IMPORTED_ENDPOINT_AUDIT'})
    h.ck('actual1/3/2/33 terminal partition', len(passed) == gate['new_objects_checked'] == 1 and gate['endpoint_audits_checked'] == 3 and len(failures) == 2 and len(blocked) == 33 and [r['module'] for r in failures] == gate['failed_modules'] == FAILED_MODULES and [r['module'] for r in blocked] == gate['blocked_modules'])
    pairs = core['pairs']+passed
    h.ck('exact ordered541 extension', len(pairs) == len(rich) == len(origins) == 541 and pairs[:540] == core['pairs'] and [h.pair(r) for r in rich] == pairs and len({r['module'] for r in pairs}) == 541)
    h.ck('both actual failures still unaccepted', not(set(FAILED_MODULES)&{r['module'] for r in pairs}))
    h.ck('remaining35 exact unaccepted source order', remaining == [t for t in targets if t['module'] != PASS_MODULE] and len(remaining) == 35 and sum(len(t['endpoints']) for t in remaining) == 76)
    outputs = {}
    records = [('core541.json',{'schema':'p196-accepted541-core/v1','accepted_count':541,'previous_accepted_count':540,'previous_core_sha256':CORE_SHA,'original538_execution_accepted_count':538,'original538_gate_sha256':GATE_SHA,'original538_whole_gate_passed':False,'original538_new_passes':1,'pairs':pairs}),('accepted541.json',rich),('accepted541_origins.json',origins),('original538_outcomes.json',gate),('remaining_original538_manifest.json',{'schema':'p196-original538-still-unaccepted-source/v1','status':'NOT_A_NEW_SELECTION_OR_EXECUTION','module_count':35,'endpoint_count':76,'original_gate_sha256':GATE_SHA,'actual_failed_modules':FAILED_MODULES,'actual_blocked_modules':gate['blocked_modules'],'targets':remaining}),('checks.json',h.C),('evidence_index.json',list(h.E.values()))]
    for name,value in records: outputs[name] = h.save(name,value)
    report = h.save('review.json',{'status':'PASS_ORIGINAL_EVIDENCE_ONLY','accepted_count':541,'adopted540_review_sha256':REVIEW_SHA,'prior540_assessment_rerun':False,'original_execution_accepted_count':538,'new_original_gate_passes':1,'new_original_in_module_axiom_audits':3,'new_original_separate_imported_endpoint_audits':3,'original_failed_modules':2,'original_blocked_modules':33,'whole_original538_gate_passed':False,'accepted_dependency_compilations_in_original_gate':0,'accepted_dependency_replays_in_original_gate':0,'qualified95fb_source_included':True,'failed_b14d_or_a2f4_accepted':False,'actual_gate_sha256':GATE_SHA,'original_plan_sha256':PLAN_SHA,'proof_calls':0,'archive_calls':0,'original_mutations':0,'checks_passed':len(h.C),'validator_sha256':H(Path(__file__).read_bytes()),'outputs':outputs})
    print(json.dumps({'status':'PASS','accepted_count':541,'checks':len(h.C),'review':report,'core':outputs['core541.json']}))

if __name__ == '__main__':
    try: main()
    except Exception as ex:
        if OUT.is_dir():
            (OUT/'failure.json').write_text(json.dumps({'status':'FAILED_NO_ACCEPTANCE','error':str(ex),'checks':h.C},indent=2)+'\n')
        raise
