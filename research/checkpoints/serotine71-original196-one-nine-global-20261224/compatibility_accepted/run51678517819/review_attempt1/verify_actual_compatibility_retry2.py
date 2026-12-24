#!/usr/bin/env python3
"""Read-only evidence verifier. No HTTP, subprocess, Lean, or checker execution.

Inputs are the original Actions ZIP, raw metadata, an exact reviewed binding
manifest, the retained original Head3 archive, and original Strong receipts.
Failure intake never grants compatibility acceptance. Output directories must
be fresh so previous observations cannot be replaced.
"""
import argparse
import hashlib
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import zipfile

DEFAULT_BINDINGS_SHA = '92c18226c92b9f67c98d6c17cad43e4ee24110aafcad41c9be1edd7d6c0fec95'

class InvalidEvidence(RuntimeError):
    pass

def need(ok, message):
    if not ok:
        raise InvalidEvidence(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def pairs(items):
    out = {}
    for k, v in items:
        need(k not in out, 'Duplicate JSON key: ' + k)
        out[k] = v
    return out

def parse(raw):
    return json.loads(raw, object_pairs_hook=pairs)

def pin(path):
    p = Path(path)
    need(p.is_file() and not p.is_symlink(), 'Missing regular input: ' + str(p))
    with p.open('rb') as f:
        digest = hashlib.file_digest(f, 'sha256').hexdigest()
    return {'path': str(p.resolve()), 'bytes': p.stat().st_size, 'sha256': digest}

def match(raw, spec, label):
    need(sha(raw) == spec['sha256'], label + ': SHA256 differs')
    if 'bytes' in spec:
        need(len(raw) == spec['bytes'], label + ': byte count differs')

def archive(raw):
    z = zipfile.ZipFile(io.BytesIO(raw))
    names = [i.filename for i in z.infolist()]
    need(len(names) == len(set(names)), 'Duplicate archive member')
    for i in z.infolist():
        p = PurePosixPath(i.filename)
        need(not p.is_absolute() and '..' not in p.parts and '\\' not in i.filename
             and p.as_posix() == i.filename and not i.is_dir(), 'Noncanonical evidence member')
        need(stat.S_IFMT(i.external_attr >> 16) in (0, stat.S_IFREG), 'Linked evidence payload')
    return z

def walk(value, pointer=''):
    if isinstance(value, dict):
        if value.get('kind') in {'repository_file', 'artifact', 'nested_archive', 'archive_member'}:
            yield pointer, value
            return
        for k, v in value.items():
            yield from walk(v, pointer + '/' + k.replace('~','~0').replace('/','~1'))
    elif isinstance(value, list):
        for i, v in enumerate(value):
            yield from walk(v, pointer + '/' + str(i))

def contains(value, wanted):
    if value == wanted:
        return True
    children = value.values() if isinstance(value, dict) else value if isinstance(value, list) else ()
    return any(contains(v, wanted) for v in children)

def original_member(head, spec, providers, handles):
    name = spec.get('archive', 'head3')
    if name == 'head3':
        return head.read(spec['member'])
    provider = providers[name]
    need(provider['kind'] == 'nested_archive' and provider['archive'] == 'head3', 'Unexpected nested archive')
    if name not in handles:
        raw = head.read(provider['member'])
        match(raw, provider, 'Original nested archive')
        handles[name] = zipfile.ZipFile(io.BytesIO(raw))
    return handles[name].read(spec['member'])

def runtime_state(rt, digest, parents=None):
    need(rt['status'] == 'passed' and rt['manifest_sha256'] == '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9', 'Runtime guard failed')
    need(rt['declared_records'] == 5145 and rt['actual_entries'] == 5151 and rt['declared_regular_files'] == 4672, 'Runtime count differs')
    need(rt['expected_records_sha256'] == rt['actual_records_sha256'] == digest, 'Full runtime representation differs')
    need(rt['missing'] == rt['extra'] == rt['changed'] == [], 'Runtime mutation detected')
    actual = rt['hydrator_parent_directories']
    names = {'runtime/checker', 'runtime/toolchain', 'runtime/system-libraries',
             'runtime/system-libraries/usr', 'runtime/system-libraries/usr/lib',
             'runtime/system-libraries/usr/lib/x86_64-linux-gnu'}
    need(set(actual) == names, 'Hydrator parent set differs')
    for n, r in actual.items():
        need(set(r) == {'path','type','mode'} and r['path'] == n and r['type'] == 'directory' and type(r['mode']) is int, 'Hydrator parent representation differs')
    if parents is not None:
        need(actual == parents, 'Hydrator parent modes changed')
    return actual

def object_state(s):
    need(s['status'] == 'passed' and s['accepted_import_count'] == s['actual_link_count'] == 7
         and s['new_object_hashes'] == {} and s['failures'] == [], 'Object/source/link guard failed')

def full_state(s, digest, parents=None):
    object_state(s)
    need(s['restored_objects'] == {'status':'passed','object_count':7}, 'Immutable object guard differs')
    return runtime_state(s['runtime'], digest, parents)

def verify(args, out):
    braw = args.bindings.read_bytes()
    need(sha(braw) == args.bindings_sha256, 'Reviewed expected-binding hash differs')
    e = parse(braw)
    explicit_run = {'id':args.expected_run_id,'run_attempt':args.expected_run_attempt,'head_sha':args.expected_source_commit}
    need(args.expected_run_id > 0 and args.expected_run_attempt > 0 and re.fullmatch(r'[0-9a-f]{40}', args.expected_source_commit), 'Explicit expected run/source binding invalid')
    need(args.expected_source_commit == e['candidate_source_commit'], 'Retry source differs from the frozen reviewed candidate')
    need(e.get('observed_run') in (None, explicit_run), 'Expected manifest and explicit run/source binding differ')
    e['observed_run'] = explicit_run
    if not args.expect_failure:
        need(e.get('physical_import_root') is True, 'Success requires the reviewed physical import-root layout')
    manifest, gate = e['manifest'], e['gate_pins']
    base = args.actual
    metadata = {k: parse((base / v).read_bytes()) for k, v in {
        'run':'run-metadata.json', 'jobs':'jobs-metadata.json', 'artifacts':'artifacts-metadata.json'}.items()}
    run = metadata['run']
    jobs = metadata['jobs'].get('jobs', [metadata['jobs']])
    artifacts = metadata['artifacts'].get('artifacts', [metadata['artifacts']])
    need(len(jobs) == len(artifacts) == 1, 'Expected one actual job and artifact')
    job, art = jobs[0], artifacts[0]
    for k, v in e['observed_run'].items():
        need(run.get(k) == v, 'Actual observed run mismatch: ' + k)
    need(run['path'].split('@')[0] == e['workflow_path'] and run['head_branch'] == e['publisher_branch']
         and run['event'] == 'push' and run['name'] == e['workflow_name'], 'Actual workflow identity differs')
    need(job['run_id'] == run['id'] and job['status'] == run['status'] == 'completed', 'Actual job/run relation differs')
    if job.get('head_sha') is not None:
        need(job['head_sha'] == run['head_sha'], 'Actual job source differs')
    need(art['workflow_run']['id'] == run['id'] and art['workflow_run']['head_sha'] == run['head_sha']
         and art['workflow_run']['head_branch'] == run['head_branch'], 'Artifact source/run differs')
    need(art['name'] == e['workflow_name'] + '-' + str(run['id']) + '-' + str(run['run_attempt']), 'Artifact attempt/name differs')
    outer_path = base / 'original-artifact.zip'
    outer_pin = pin(outer_path)
    need(art['size_in_bytes'] == outer_pin['bytes'] and art['digest'] == 'sha256:' + outer_pin['sha256'], 'Actual artifact metadata/hash mismatch')
    outer = archive(outer_path.read_bytes())
    need(outer.namelist() == ['r71-compatibility-evidence.zip'], 'Expected untouched outer Actions artifact')
    inner = outer.read('r71-compatibility-evidence.zip')
    z = archive(inner)
    read = z.read
    obj = lambda n: parse(read(n))
    names = set(z.namelist())
    seen = set()
    for name, spec in e['bootstrap_files'].items():
        p = 'r71-bootstrap/' + name
        match(read(p), spec, p)
        seen.add(p)
    need(sha(read('r71-bootstrap/gate_pins.json')) == e['pins_sha256'] and obj('r71-bootstrap/gate_pins.json') == gate, 'Actual gate pins differ')
    need(obj('r71-bootstrap/compatibility_inputs.json') == manifest, 'Actual active provider manifest differs')
    seen.add('r71-bootstrap/gate_pins.json')
    for name,spec in e['auxiliary_bootstrap_files'].items():
        path = 'r71-bootstrap/' + name
        match(read(path),spec,'Pinned auxiliary provenance')
        seen.add(path)
    proof = 'r71-compatibility/evidence/'
    rraw = read(proof + 'run.json')
    r = parse(rraw)
    seen.add(proof + 'run.json')
    need(r['schema'] == 'p196-r71-two-consumer-context-receipt-v1'
         and r['source_commit'] == run['head_sha'] and r['gate_pins_sha256'] == e['pins_sha256'], 'Actual run receipt binding differs')
    need(r['old_source_compilations'] == r['new_theorem_credit'] == r['canonical_key_updates'] == 0
         and r['global_three_nine_accepted'] is False, 'Native scope or credit changed')
    need(r['original_strong_context_sha256'] == gate['original_strong_context_sha256'] and r['runtime'] == gate['runtime'], 'Selected original context/runtime differs')
    ip = proof + 'imports/'
    iraw = read(ip + 'intake.json')
    intake = parse(iraw)
    need(r['intake_sha256'] == sha(iraw), 'Actual intake hash differs')
    need(intake['status'] == 'inputs_restored' and intake['native_commands_run'] == 0
         and intake['original_context_compatibility'] == 'UNVERIFIED' and intake['compatibility_receipt'] is None, 'Input restoration acceptance was relabelled')
    need(intake['manifest_sha256'] == gate['files']['compatibility_inputs.json']
         and intake['selected_variants'] == intake['context_conflicts'] == manifest['selected_variants'], 'Actual import provenance differs')
    seen.add(ip + 'intake.json')
    for n in ['compatibility_inputs.json', 'compatibility-plan.json']:
        need(read(ip+n) == read('r71-bootstrap/'+n), 'Restored packet bytes differ')
        seen.add(ip+n)
    rows = {x['module']:x for x in manifest['imports']}
    order = gate['expected_modules']
    need([x['module'] for x in intake['modules']] == order and len(rows) == 7, 'Actual seven-module set/order differs')
    snapshot = {n.replace('.','/')+'.olean':rows[n]['object']['sha256'] for n in order}
    graph = {n:[x for x in rows[n]['imports'] if x.startswith(('P196.','P196Research13.'))] for n in order}
    need(r['selected_object_hashes'] == intake['object_snapshot'] == snapshot and r['source_graph'] == graph, 'Actual source/object graph differs')
    need(r['selected_source_hashes'] == {n:rows[n]['source']['sha256'] for n in order}, 'Actual source identities differ')
    first = next(iter(r['selected_object_links'].values()))['target']
    import_root = PurePosixPath(first.split('/P196/')[0])
    temp = import_root.parent
    need(import_root.name == 'r71-compatibility-imports' and import_root.is_absolute(), 'Actual import root differs')
    work = temp/'r71-compatibility'
    expected_lean_path = import_root if e.get('physical_import_root', False) else work/'objects'
    need(r['lean_path'] == str(expected_lean_path), 'Actual recorded LEAN_PATH differs from reviewed layout')
    need(r['selected_object_links'] == {p:{'target':str(import_root/p),'object_sha256':h} for p,h in snapshot.items()}, 'Actual controlled link targets differ')
    match(args.head_original_zip.read_bytes(), e['original_head_archive'], 'Original Head3 archive')
    head = zipfile.ZipFile(args.head_original_zip)
    handles = {}
    for actual in intake['modules']:
        n = actual['module']; wanted = rows[n]; stem = n.replace('.','/')
        need(actual['source_sha256'] == wanted['source']['sha256'] and actual['object_sha256'] == wanted['object']['sha256']
             and actual['source_bytes'] == wanted['source']['bytes'] and actual['object_bytes'] == wanted['object']['bytes'], 'Actual source/object pair differs')
        need(actual['imports'] == wanted['imports'] and actual['source_provider'] == wanted['source']
             and actual['object_provider'] == wanted['object'] and actual['original_acceptance'] == wanted['original_acceptance'], 'Actual provider record differs')
        need(actual['source_path'] == str(work/'evidence'/'imports'/(stem+'.lean')) and actual['object_path'] == str(import_root/(stem+'.olean')), 'Actual literal path differs')
        source = read(ip+stem+'.lean'); match(source,wanted['source'],'Actual original source')
        ref = e['original_head_sources'][n]
        old = head
        for parent in ref['archive_chain']:
            if parent not in handles:
                handles[parent] = zipfile.ZipFile(io.BytesIO(head.read(parent)))
            old = handles[parent]
        original_source = old.read(ref['member']); match(original_source,ref,'Archived original source')
        need(source == original_source, 'Actual source differs from original archive')
        seen.add(ip+stem+'.lean')
    need(len(intake['records']) == len(manifest['records']) == 2, 'Strong raw record count differs')
    for actual,spec in zip(intake['records'],manifest['records']):
        path = ip+'original-records/'+spec['id']+'.json'; raw = read(path)
        match(raw,spec,'Actual Strong raw receipt')
        original = (args.strong_original_records/(spec['id']+'.json')).read_bytes()
        match(original,spec,'Original Strong raw receipt'); need(raw == original,'Strong raw receipt changed')
        need(actual['provider'] == spec and actual['sha256'] == spec['id'], 'Actual Strong receipt locator differs')
        for row in rows.values():
            a = row['original_acceptance']
            if a.get('record_sha256') == spec['id']:
                need(contains(parse(raw),a['record_module_entry']), 'Accepted Strong module binding absent')
        seen.add(path)
    specs = [(p,s) for p,s in walk(manifest) if not(p.startswith('/providers/') or p.startswith('/records/') or re.fullmatch(r'/imports/[0-9]+/(source|object)',p))]
    need(len(specs) == len(intake['receipts']) == 20, 'Original trace/report receipt scope differs')
    for actual,(pointer,spec) in zip(intake['receipts'],specs):
        path = ip+'original-receipts/'+spec['sha256']+'.bin'; raw = read(path)
        match(raw,spec,'Actual original receipt')
        need(raw == original_member(head,spec,manifest['providers'],handles), 'Actual receipt differs from original archive')
        need(actual['provider'] == spec and actual['manifest_pointer'] == pointer
             and actual['sha256'] == spec['sha256'] and actual['bytes'] == len(raw), 'Actual receipt locator/hash differs')
        seen.add(path)
    for h in handles.values(): h.close()
    head.close()
    rt = e['runtime_export']
    runtime_raw = read('runtime-evidence/runtime_manifest.json')
    need(sha(runtime_raw) == rt['manifest_sha256'] and runtime_raw == read('r71-bootstrap/runtime_manifest.json'), 'Runtime manifest bytes differ')
    runtime = parse(runtime_raw)
    runtime_rows = {x['path']:x for x in runtime['files']}
    need(len(runtime_rows) == len(runtime['files']) == 5145, 'Runtime manifest count differs')
    fields = {'file':{'path','type','bytes','mode','sha256','source'}, 'directory':{'path','type','mode','source'}, 'symlink':{'path','type','source','source_target','target'}}
    need(all(set(x) == fields[x['type']] for x in runtime_rows.values()), 'Runtime inventory field set differs')
    need({k:sum(x['type'] == k for x in runtime_rows.values()) for k in fields} == {'file':4672,'directory':461,'symlink':12}, 'Runtime kind counts differ')
    runtime_digest = sha(json.dumps(runtime_rows,sort_keys=True,separators=(',',':')).encode())
    export_raw = read('runtime-evidence/export_receipt.json')
    need(sha(export_raw) == rt['export_receipt_sha256'], 'Original runtime export receipt differs')
    export = parse(export_raw)
    need(export['status'] == 'PASS_TOOL_EXPORT' and export['bundle_sha256'] == rt['bundle_sha256']
         and export['bundle_bytes'] == rt['bundle_bytes'] and export['manifest_sha256'] == rt['manifest_sha256'], 'Runtime export/bundle binding differs')
    outcomes = obj('runtime-evidence/job_outcomes.json')
    need(outcomes['run_id'] == str(rt['run_id']) and outcomes['commit'] == 'f4f212529c90473e67ab365a992af37a9d9d5df9'
         and outcomes['outcomes']['PACKAGE_OUTCOME'] == 'success' and outcomes['outcomes']['CATALOG_OUTCOME'] == 'failure', 'Original runtime outcome provenance differs')
    hydration = obj('r71-runtime-hydration.json')
    expected_hydration = {
        'status':'EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH','artifact_id':rt['artifact_id'],
        'workflow_run':rt['run_id'],'artifact_sha256':rt['artifact_sha256'],'bundle_sha256':rt['bundle_sha256'],
        'manifest_sha256':rt['manifest_sha256'],'export_receipt_sha256':rt['export_receipt_sha256'],
        'destination':'/workspace/scratch/ffba608bf883/native_runtime','records_verified':5145,
        'regular_files_verified':4672,'native_processes_launched':0,'runtime_builds':0,'p196_compilations':0,
        'p196_replays':0,'proof_acceptance_credit':0,'source_workflow_catalogue_failure_preserved':True,
    }
    need(all(hydration.get(k) == v for k,v in expected_hydration.items()) and hydration['source_workflow_outcomes'] == outcomes, 'Actual runtime hydration receipt differs')
    need(parse(read('r71-runtime-hydration.log').strip()) == hydration, 'Hydrator stdout and receipt differ')
    bootstrap = obj('r71-runtime-bootstrap-status.json')
    need(bootstrap['status'] == 'passed' and bootstrap['parent_exit'] == bootstrap['download_exit'] == bootstrap['hydration_exit'] == 0
         and bootstrap['native_processes_started'] == 0, 'Runtime bootstrap did not pass')
    need(set(bootstrap['files']) == {'r71-runtime-original.zip','r71-runtime-parent.log','r71-runtime-download.log','r71-runtime-hydration.log'}, 'Runtime bootstrap inventory differs')
    for name,spec in bootstrap['files'].items():
        if name == 'r71-runtime-original.zip':
            need(spec == {'bytes':rt['artifact_bytes'],'sha256':rt['artifact_sha256']}, 'Original downloaded runtime binding differs')
        else:
            match(read(name),spec,'Actual runtime bootstrap log')
    seen.update(['runtime-evidence/runtime_manifest.json','runtime-evidence/export_receipt.json','runtime-evidence/job_outcomes.json',
                 'r71-runtime-hydration.json','r71-runtime-bootstrap-status.json','r71-runtime-parent.log',
                 'r71-runtime-download.log','r71-runtime-hydration.log'])
    targets = gate['native_scope']['official_replay_modules']
    variants = {x['module'] for x in manifest['selected_variants']}
    affected = []
    for name in order:
        if name not in variants and any(x in variants or x in affected for x in graph[name]): affected.append(name)
    need(affected == targets == r['affected_consumers'], 'Actual affected consumer cone differs')
    failed = args.expect_failure
    count = 1 if failed else 2
    need(len(r['stages']) == r['native_processes_started'] == r['native_launch_attempts'] == count, 'Actual native stage count differs')
    conclusion = 'failure' if failed else 'success'
    need(run['conclusion'] == job['conclusion'] == conclusion, 'Actual GitHub run/job outcome differs from audit mode')
    step_by_name = {x['name']:x for x in job['steps']}
    for name in ['Preserve and verify exact bootstrap inputs','Restore the exact previously exported runtime',
                 'Preserve every actual compatibility input and diagnostic','Run actions/upload-artifact@v4']:
        need(step_by_name[name]['conclusion'] == 'success', 'Actual workflow evidence/bootstrap step failed: '+name)
    need(step_by_name['Verify exactly two reused objects in the selected context']['conclusion'] == conclusion, 'Actual checker workflow step outcome differs')
    parents = full_state(r['before_native'],runtime_digest)
    stage_summary = []
    for i,s in enumerate(r['stages']):
        name = targets[i]; oh = snapshot[name.replace('.','/')+'.olean']; log = str(i+1).zfill(2)+'-compatibility-replay.log'
        need(s['module'] == name and s['command'] == ['/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker',name]
             and s['cwd'] == str(work/'lean') and s['log'] == log, 'Actual checker argv/order/cwd differs')
        need(s['object_sha256_before'] == s['object_sha256_after'] == oh, 'Actual target object changed')
        need(s['returncode'] == (1 if failed else 0) and s['status'] == ('failed' if failed else 'passed') and not s.get('timeout',False)
             and 'launch_error' not in s, 'Actual checker exit differs')
        need(isinstance(s['seconds'],(int,float)) and math.isfinite(s['seconds']) and s['seconds'] >= 0, 'Actual native timing is invalid')
        raw = read(proof+log); need(sha(raw) == s['log_sha256'], 'Actual checker log hash differs')
        if failed:
            need(raw == b'uncaught exception: Could not find any oleans for: P196.Direct196Nongrowth.IncomingNineEighteen\n', 'Observed module-discovery failure changed')
        parents = full_state(s['postcheck'],runtime_digest,parents)
        seen.add(proof+log)
        stage_summary.append({'module':name,'returncode':s['returncode'],'seconds':s['seconds'],'object_sha256':oh,'log_sha256':sha(raw),'log_bytes':len(raw)})
    full_state(r['latest_postcheck'],runtime_digest,parents)
    if failed:
        need(r['status'] == 'failed' and 'context_compatibility' not in r, 'Failed run claims compatibility acceptance')
        need(r['failure'] == 'Actual compatibility replay failed: '+targets[0], 'Actual failure reason differs')
        object_state(r['failure_postcheck'])
        runtime_state(r['failure_runtime_postcheck'],runtime_digest,parents)
    else:
        need(r['status'] == 'passed', 'Actual controller did not pass')
        full_state(r['final_postcheck'],runtime_digest,parents)
        c = r['context_compatibility']
        need(c['status'] == 'accepted_same_object_context' and c['selected_objects'] == snapshot
             and c['affected_consumers'] == targets and c['original_keys_relabelled'] is False, 'Actual compatibility conclusion differs')
    need(names == seen, 'Unexpected or missing evidence member: '+repr(sorted(names^seen)))
    need(not any(n.endswith(('.olean','.ilean')) or '/objects/' in n or 'r71-compatibility-imports/' in n
                 or 'r71-compatibility-cache/' in n for n in names), 'Old object/cache payload exported')
    observed = out/'observed'; observed.mkdir()
    for n in ['run-metadata.json','jobs-metadata.json','artifacts-metadata.json','original-job.log']:
        if (base/n).exists(): (observed/n).write_bytes((base/n).read_bytes())
    (observed/'run.json').write_bytes(rraw)
    for n in names:
        if n.endswith('.log') and not n.startswith('r71-bootstrap/'):
            p = observed/'logs'/n; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(read(n))
    return {
        'status':'VERIFIED_FAILURE_UNACCEPTED' if failed else 'PASS_ACTUAL_TWO_CONSUMER_COMPATIBILITY',
        'compatibility_accepted':not failed,'actual_run_id':run['id'],'actual_job_id':job['id'],'actual_artifact_id':art['id'],
        'source_commit':run['head_sha'],'actual_run_conclusion':run['conclusion'],'actual_job_conclusion':job['conclusion'],
        'outer_artifact':outer_pin,'inner_evidence':{'bytes':len(inner),'sha256':sha(inner),'members':len(names)},
        'run_receipt_sha256':sha(rraw),'stage_results':stage_summary,
        'native_processes_started':count,'native_launch_attempts':count,'second_checker_started':not failed,
        'failure':r.get('failure'),'failure_classification':'module_discovery_before_target_check' if failed else None,
        'mathematical_incompatibility_verdict':None,'original_sources_byte_identical':7,'selected_objects_bound':7,
        'original_strong_raw_records_verified':2,'original_raw_reports_and_receipts_verified':15,'original_traces_verified':5,
        'full_runtime_records':5145,'ordinary_hydrator_parents':6,'all_actual_recorded_postchecks_passed':True,
        'runtime_parent_download_hydration_exits':[0,0,0],'old_source_compilations':0,'new_theorem_credit':0,
        'canonical_key_updates':0,'global_three_nine_accepted':False,'old_objects_exported':False,
        'p196_status':'UNRESOLVED','native_proof_processes_by_verifier':0,'network_requests_by_verifier':0,
        'original_inputs_untouched':True,'expected_bindings_sha256':args.bindings_sha256,'explicit_expected_run_binding':explicit_run,
    }

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--actual',type=Path,required=True)
    p.add_argument('--expected-run-id',type=int,required=True)
    p.add_argument('--expected-run-attempt',type=int,required=True)
    p.add_argument('--expected-source-commit',required=True)
    p.add_argument('--bindings',type=Path,default=Path(__file__).with_name('RETRY2_VERIFIER_EXPECTED_BINDINGS.json'))
    p.add_argument('--bindings-sha256',default=DEFAULT_BINDINGS_SHA)
    p.add_argument('--head-original-zip',type=Path,default=Path('/tmp/p196-head3-intake71/original-ci-artifact.zip'))
    p.add_argument('--strong-original-records',type=Path,default=Path('/tmp/p196-strong-entry-intake71/accepted_records'))
    p.add_argument('--expect-failure',action='store_true')
    p.add_argument('--output',type=Path,required=True)
    args = p.parse_args()
    args.output.mkdir(parents=True,exist_ok=False)
    try:
        result = verify(args,args.output)
        code = 2 if args.expect_failure else 0
    except Exception as exc:
        result = {'status':'UNACCEPTED_AUDIT_ERROR','compatibility_accepted':False,
                  'failure':{'type':type(exc).__name__,'message':str(exc)},'original_inputs_untouched':True,
                  'native_proof_processes_by_verifier':0,'network_requests_by_verifier':0,'p196_status':'UNRESOLVED'}
        code = 1
    raw = (json.dumps(result,indent=2)+'\n').encode()
    path = args.output/'ACCEPTANCE_REVIEW.json'; path.write_bytes(raw)
    print(json.dumps({'status':result['status'],'compatibility_accepted':result['compatibility_accepted'],
                      'review':str(path),'sha256':sha(raw),'failure':result.get('failure')}))
    return code

if __name__ == '__main__':
    sys.exit(main())
