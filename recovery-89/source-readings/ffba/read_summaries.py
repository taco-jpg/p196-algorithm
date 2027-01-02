import base64
import collections
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
checks = collections.Counter()

def need(ok, label, kind):
    checks[kind] += 1
    if not ok:
        raise AssertionError(label)

def pin(raw):
    b = raw.encode('utf-8') if isinstance(raw, str) else raw
    return {'bytes': len(b), 'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'sha256': hashlib.sha256(b).hexdigest()}

def equal(a, b, label, kind='joins'):
    need(a == b, label, kind)

raw = json.loads((ROOT / 'TRANSFER.json').read_text())['selector_raw']
equal(pin(raw), {'bytes':1288509, 'git_blob':'568733b652f21a98e64b701498191448612b687c', 'sha256':'13e8f2924972aa34b20709897630df026171f42f8c4ba648002e830abb2d4cb4'}, 'selector', 'identity')
s = json.loads(raw)
equal(len(s['rows']), 14, 'fourteen bodies')
headers = {}
for h in s['original_native_commit_headers']:
    b = base64.b64decode(h['raw_base64'], validate=True)
    equal(len(b), h['native_bytes'], 'native bytes', 'native_headers')
    equal(hashlib.sha1(b'commit ' + str(len(b)).encode() + b'\0' + b).hexdigest(), h['sha'], 'native commit', 'native_headers')
    lines = b.decode().split('\n\n', 1)[0].splitlines()
    equal([x[5:] for x in lines if x.startswith('tree ')], [h['tree']], 'native tree', 'native_headers')
    equal([x[7:] for x in lines if x.startswith('parent ')], h['parents'], 'native parents', 'native_headers')
    need(h['sha'] not in headers, 'unique native header', 'native_headers')
    headers[h['sha']] = h
equal(len(headers), 13, 'thirteen native headers')

out, by_source, unique_observations = [], {}, {}
allowed = {'PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS', 'COMPILE_OR_INLINE_AUDIT_REJECTED', 'IMPORTED_AXIOM_AUDIT_REJECTED', 'UNENTERED_BLOCKED'}
zero_fields = ['accepted_provider_compiles', 'accepted_provider_replays', 'source_entry_claims_for_blocked_targets', 'p196_impossibility_claims', 'verified_existing_canonical_modules', 'canonical_new_mathematics_credit', 'verified_local_predicate_refutation_modules', 'repository_api_mutations', 'repository_checkpoint_operations']
for i, r in enumerate(s['rows']):
    equal(pin(r['complete_utf8']), r['identity'], f'body {i}', 'identity')
    for k in ['bytes', 'git_blob']:
        equal(r['tuple'][k], r['identity'][k], f'tuple {i} {k}', 'identity')
    equal(r['tuple']['mode'], '100644', f'mode {i}')
    equal(r['tuple']['type'], 'blob', f'type {i}')
    for v in r['original_versions']:
        equal(v['tuple'], r['tuple'], f'version tuple {i}', 'preservation')
        need(v['path'] in r['original_path_spellings'], f'version path {i}', 'preservation')
        for o in v['occurrences']:
            need(o['commit'] in headers, f'occurrence header {i}', 'preservation')
    for c in r['selected_group_contexts']:
        need(c['path'] in r['original_path_spellings'], f'context path {i}', 'preservation')
        equal(c['prefix'] + '/' + c['relative'], c['path'], f'context inverse {i}', 'preservation')
    x = json.loads(r['complete_utf8'])
    equal(x['schema'], 'FFBA_PADDED_ARTIFACT_ONLY_RESULT_V1', f'schema {i}')
    for k in zero_fields:
        equal(x[k], 0, f'{i} {k}', 'scope')
    equal(x['original_202_reentry'], False, f'{i} original202', 'scope')
    equal(x['finite_observer_results_do_not_establish_P196'], True, f'{i} unresolved', 'scope')
    targets = []
    for j, t in enumerate(x['targets']):
        need(t['status'] in allowed, f'{i}/{j} status', 'status')
        blocked = t['status'] == 'UNENTERED_BLOCKED'
        equal(t['verification_status'], None if blocked else t['status'], f'{i}/{j} verification', 'status')
        equal(t['invocations'], 0 if blocked else 1, f'{i}/{j} invocation', 'status')
        equal(t['original_entry'] is None, blocked, f'{i}/{j} entry presence', 'status')
        equal(bool(t['blocked_by']), blocked, f'{i}/{j} blockers', 'status')
        equal(t['expected_public_theorem_audits'], t['expected_imported_axiom_reports'], f'{i}/{j} expected audit counts', 'status')
        e = t['original_entry']
        entry_view = None
        if e is not None:
            b = e['binding']
            for k in ['module', 'source', 'verification_scope', 'proof_claim']:
                equal(b[k], t[k], f'{i}/{j} binding {k}')
            equal(len(b['ordered_audits']), t['expected_public_theorem_audits'], f'{i}/{j} ordered audits')
            equal(x['root_bindings'][t['source']['git_blob']], e['commit'], f'{i}/{j} root binding')
            equal(e['readback_complete'], True, f'{i}/{j} historical readback')
            entry_view = {k: e[k] for k in ['commit','binding_path','binding_identity','local_status','source_invocations','readback_complete']}
            entry_view.update({'bound_run_id': b.get('run_id'), 'bound_head': b.get('head'), 'ordered_audits': b['ordered_audits'], 'continuation': {k:e[k] for k in ['schema','readback_schema','original_run_source_invocations','maximum_total_selected_source_native_entries','recursive_continuation'] if k in e}})
        view = {k:t[k] for k in ['module','source','status','verification_status','verification_scope','proof_claim','expected_public_theorem_audits','expected_imported_axiom_reports','expected_existing_api_type_checks','invocations','record_path','blocked_by']}
        view.update({'summary_pointer': '/targets/' + str(j), 'historical_entry': entry_view, 'current_native_credit': False})
        targets.append(view)
        key = (x['run_id'], t['module'], t['source']['git_blob'])
        bare = {k:t[k] for k in t if k != 'original_entry'}
        if key in unique_observations:
            equal(unique_observations[key]['target'], bare, f'{i}/{j} repeated same run target', 'deduplication')
            unique_observations[key]['summary_indices'].append(i)
        else:
            unique_observations[key] = {'target': bare, 'summary_indices':[i], 'run_id':x['run_id']}
        skey = t['module'] + '@' + t['source']['git_blob']
        by_source.setdefault(skey, {'module':t['module'], 'source':t['source'], 'events':[]})['events'].append({'summary_index':i, 'run_id':x['run_id'], 'status':t['status'], 'invocations':t['invocations']})
    accepted = [t for t in x['targets'] if t['status'] == 'PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS']
    equal(sum(t['expected_public_theorem_audits'] for t in accepted), x['verified_public_theorem_audits'], f'{i} reported public audit count', 'status')
    equal(sum(len(t['expected_existing_api_type_checks']) for t in accepted), x['verified_existing_imported_api_audits'], f'{i} reported imported API count', 'status')
    equal(x['status'] == 'PASS', len(accepted) == len(x['targets']), f'{i} aggregate status', 'status')
    out.append({'index':i,'body':r['identity'],'original_paths':r['original_path_spellings'],'original_versions':r['original_versions'],'run_id':x['run_id'],'head':x['head'],'historical_aggregate_status':x['status'],'reported_public_audits':x['verified_public_theorem_audits'],'reported_existing_imported_api_audits':x['verified_existing_imported_api_audits'],'targets':targets,'current_native_credit':False})

before = json.loads(s['rows'][2]['complete_utf8'])
after = json.loads(s['rows'][8]['complete_utf8'])
equal(before['targets'], after['targets'], 'before/final targets literal', 'deduplication')
equal(set(after)-set(before), {'final_evidence_carrier'}, 'before/final added field', 'deduplication')
equal([k for k in before if before[k] != after[k]], ['artifact_count'], 'before/final changed field', 'deduplication')
equal([before['artifact_count'], after['artifact_count']], [6,7], 'before/final carrier count', 'deduplication')
observations = list(unique_observations.values())
counts = dict(collections.Counter(o['target']['status'] for o in observations))
result = {'schema':'p196.tail624.ffba14.original-summary-qualification.v1','status':'PASS_RECORDED_STATUS_AND_PRESERVATION_JOINS_ONLY','selector':pin(raw),'interval':s['interval'],'reader':pin(Path(__file__).read_bytes()),'conditions':sum(checks.values()),'checks':dict(checks),'original_summary_bodies':14,'original_summary_bytes':sum(r['identity']['bytes'] for r in s['rows']),'original_native_commit_headers':13,'distinct_runs':len({x['run_id'] for x in out}),'summary_target_occurrences':sum(len(x['targets']) for x in out),'distinct_run_module_source_observations':len(observations),'distinct_run_status_counts':counts,'unique_module_source_pairs':len(by_source),'summaries':out,'source_history':list(by_source.values()),'before_final_pair':{'before':s['rows'][2]['identity'],'final':s['rows'][8]['identity'],'targets_literal':True,'only_changes':['artifact_count:6 -> 7','final_evidence_carrier added'],'both_original_bodies_preserved':True,'counted_as_one_run':True},'qualification':{'basis':'Authenticated original summary records and complete selected historical commit headers. Status labels, source identities, expected query names, blocking relations and embedded binding joins are preserved. No underlying compiler logs, object carriers or complete Lean proof bodies were independently audited here.','entry_counter':'Embedded original_entry.source_invocations is the pre-Popen reservation snapshot; target.invocations is the recorded target entry count. They are kept separately.','queries':'Expected public audit counts and expected existing API names are not promoted into independent type or axiom verification. Reported successful summary totals are checked only for internal correspondence.','continuation':'A later PASS for the same exact source does not erase prior blocked status or grant acceptance to another source body or module identity.','mathematics':'Finite prefixes, conditional transfer theorems, fixed-depth ancestry obstructions and local counterexample claims do not establish an all-time literal196 result.','scope_owner':'Intake owns original source-body reading, full chronology and physical placement; Recovery owns the selected Prebadge bodies.'},'original_endpoint_requests':0,'new_native_execution':False,'current_native_credit':False,'full_repository_acceptance':False,'P196_status':'UNRESOLVED'}
result_raw = json.dumps(result,sort_keys=True,ensure_ascii=False,indent=2)+'\n'
(ROOT/'QUALIFICATION.json').write_text(result_raw)
print(json.dumps({'status':result['status'],'identity':pin(result_raw),'conditions':result['conditions'],'counts':counts,'target_occurrences':result['summary_target_occurrences'],'distinct_observations':len(observations),'source_pairs':len(by_source)},sort_keys=True))
