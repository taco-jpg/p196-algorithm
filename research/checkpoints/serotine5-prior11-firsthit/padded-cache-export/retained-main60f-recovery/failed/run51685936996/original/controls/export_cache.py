#!/usr/bin/env python3
"""Finite copy-only export from one exact old cache. Never runs proof tools."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, importlib.util, json, os, re, stat, sys, time
SOURCE = '92af573a93dc23479019fd189ca711318fb086a1'
ROOT_MODULE = 'P196.PaperX07Rigidity.Padded'
TOOLCHAIN = 'leanprover/lean4:v4.19.0'
ORIGINAL_CACHE_KEY = 'lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-92af573a93dc23479019fd189ca711318fb086a1-51571338698-1'
CACHE_KEY = 'lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-60f846f71b8d872c2ae59fbd8968ee9ae3860442-51680675507-1'
TRANSPORT_SOURCE = '60f846f71b8d872c2ae59fbd8968ee9ae3860442'
REPORT_SHA = '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d'
VERIFIER_SHA = '825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9'
POLICY_SHA = '95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
FOUNDATION_CONTEXT = {'source_sha256':'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57','object_sha256':'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4','object_bytes':13922984,'trace_sha256':'9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea','trace_bytes':24198,'accepted_key':'24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7'}
MAX_FILE, MAX_EXPORT = 128 << 20, 512 << 20
def need(condition, message):
    if not condition: raise RuntimeError(message)
def sha(data): return hashlib.sha256(data).hexdigest()
def safe_rel(name):
    need(isinstance(name, str), 'Relative path must be text')
    p = PurePosixPath(name)
    need(not p.is_absolute() and str(p) == name and bool(p.parts) and '\\' not in name and all(x not in ('', '.', '..') for x in p.parts), 'Unsafe relative path')
    return p
def regular(root, name):
    root = Path(root); rel = safe_rel(name)
    need(root.is_dir() and not root.is_symlink(), 'Invalid input root')
    resolved = root.resolve(strict=True); p = root
    for part in rel.parts:
        p = p / part
        need(not p.is_symlink(), 'Input symlink rejected')
    need(p.resolve(strict=True).is_relative_to(resolved) and stat.S_ISREG(p.stat().st_mode), 'Input escaped root or is not regular')
    need(p.stat().st_size <= MAX_FILE, 'Input exceeds bounded size')
    return p
def read_pin(root, pin):
    data = regular(root, pin['path']).read_bytes()
    need(len(data) == pin['bytes'] and sha(data) == pin['sha256'], 'Pinned input changed: '+pin['path'])
    return data
def write_bytes(root, name, data):
    p = Path(root).joinpath(*safe_rel(name).parts); p.parent.mkdir(parents=True, exist_ok=True)
    need(not p.exists() and not p.is_symlink(), 'Refusing to replace exported bytes')
    p.write_bytes(data)
    return {'path':name, 'bytes':len(data), 'sha256':sha(data)}
def save_json(path, value):
    path = Path(path); temporary = path.with_name(path.name+'.tmp')
    need(not temporary.exists() and not temporary.is_symlink(), 'Unexpected temporary output')
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True)+'\n'); temporary.replace(path)

def check_packet(packet, expected):
    packet = Path(packet)
    need(re.fullmatch(r'[0-9a-f]{64}', expected) is not None, 'Invalid input pin')
    raw = regular(packet, 'inputs.json').read_bytes()
    need(sha(raw) == expected, 'Input manifest SHA mismatch')
    plan = json.loads(raw)
    need(plan['schema'] == 'p196-original-cache-export-v1', 'Wrong copy-only schema')
    need(plan['source_commit'] == SOURCE and plan['root_module'] == ROOT_MODULE, 'Wrong historical scope')
    need(plan['cache_key'] == CACHE_KEY and plan['cache_path'] == 'lean/.lake' and plan['toolchain'] == TOOLCHAIN, 'Wrong cache/path/toolchain')
    need(set(plan['control_files']) == {'export_cache.py','lean_source.py'}, 'Unexpected controls')
    for name, pin in plan['control_files'].items():
        need(pin['path'] == name, 'Control filename mismatch'); read_pin(packet, pin)
    need(plan['control_files']['lean_source.py']['sha256'] == POLICY_SHA, 'Changed source parser')
    need(Path(__file__).resolve() == regular(packet, 'export_cache.py').resolve(), 'Wrong exporter file')
    need(plan['report']['sha256'] == REPORT_SHA, 'Wrong original report')
    report_raw = read_pin(packet, plan['report']); report = json.loads(report_raw)
    need(report['status'] == 'passed' and report['source_commit'] == SOURCE and report['errors'] == [], 'Original acceptance not passed')
    need(report['toolchain'] == TOOLCHAIN and report['verification_script_sha256'] == VERIFIER_SHA, 'Original verifier/toolchain differs')
    need(report['verification_support_sha256']['lean_source.py'] == POLICY_SHA, 'Original source parser differs')
    need(all(report['phases'][p]['status'] == 'passed' for p in ('rules','build','kernel_replay','axioms')) and report['phases']['kernel_replay']['incomplete_count'] == 0, 'Original phase incomplete')
    need(set(report['allowed_axioms']) == {'propext','Classical.choice','Quot.sound'}, 'Original axiom policy differs')
    need(plan['original_verifier']['sha256'] == VERIFIER_SHA, 'Wrong retained verifier'); read_pin(packet, plan['original_verifier'])
    need(read_pin(packet, plan['toolchain_file']).decode().strip() == TOOLCHAIN, 'Toolchain file differs')
    need(plan['foundation_context'] == FOUNDATION_CONTEXT, 'Known Foundation context changed')
    origin = plan['original_cache_origin']
    origin_run = json.loads(read_pin(packet, origin['run_metadata']))
    need(origin_run['id'] == 51571338698 and origin_run['run_attempt'] == 1 and origin_run['head_branch'] == 'main' and origin_run['head_sha'] == SOURCE, 'Wrong original cache scope')
    need(('Cache saved with key: '+ORIGINAL_CACHE_KEY) in read_pin(packet, origin['verify_job_log']).decode(), 'Original cache-save evidence missing')
    read_pin(packet, origin['verify_workflow'])
    need(plan['proof_acceptance_origin'] == {'source_commit': '92af573a93dc23479019fd189ca711318fb086a1', 'canonical_run': 51571338698, 'canonical_attempt': 1, 'report_sha256': '8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d', 'report_git_blob': 'fe957dc781a172e73ced728f21e2f10a62d5a337'}, 'Original proof origin changed')
    check_transport_origin(packet, plan['transport_cache_origin'])
    spec = importlib.util.spec_from_file_location('original_copy_source_policy', regular(packet, 'lean_source.py'))
    policy = importlib.util.module_from_spec(spec); spec.loader.exec_module(policy)
    modules, order = plan['modules'], plan['import_order']
    need(plan['external_imports'] == ['Std'], 'Unexpected external import set')
    need(len(modules) == plan['expected_module_count'] == 11 and len(order) == len(set(order)) and set(order) == set(modules), 'Malformed closure scope/order')
    graph, seen = {}, set()
    for module in order:
        need(re.fullmatch(r'P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+', module) is not None, 'Invalid module name')
        pin = modules[module]
        source = read_pin(packet, {'path':pin['source_path'],'bytes':pin['source_bytes'],'sha256':pin['source_sha256']})
        need(pin['source_sha256'] == report['source_modules_sha256'][module], 'Source differs from original report')
        need(pin['accepted_key'] == report['phases']['kernel_replay']['accepted_module_keys'][module], 'Accepted key differs from original report')
        imports = policy.imports(source.decode())
        need(imports == pin['imports'], 'Source import map changed')
        deps = [m for m in imports if m.startswith('P196.')]
        need(set(deps) <= seen and set(imports)-set(deps) <= set(plan['external_imports']), 'Missing/non-topological import')
        graph[module] = deps; seen.add(module)
    reached = set()
    def visit(module):
        if module in reached: return
        reached.add(module)
        for dependency in graph[module]: visit(dependency)
    visit(ROOT_MODULE)
    need(reached == set(modules), 'Extra or omitted closure module')
    return plan, report, report_raw

def check_transport_origin(packet, origin):
    expected = {'source_commit':TRANSPORT_SOURCE,'workflow_run':51680675507,
                'workflow_attempt':1,'verify_job':159755072149,'head_branch':'main',
                'event':'push','cache_key':CACHE_KEY,'run_conclusion':'failure'}
    need(all(origin[k] == v for k,v in expected.items()), 'Wrong later transport identity')
    run = json.loads(read_pin(packet, origin['run_metadata']))
    need(run['id'] == expected['workflow_run'] and run['run_attempt'] == 1 and
         run['head_sha'] == TRANSPORT_SOURCE and run['head_branch'] == 'main' and
         run['event'] == 'push' and run['status'] == 'completed' and run['conclusion'] == expected['run_conclusion'],
         'Later transport run provenance differs')
    jobs = json.loads(read_pin(packet, origin['jobs_metadata']))['jobs']
    selected = [j for j in jobs if j['id'] == expected['verify_job']]
    need(len(selected) == 1, 'Later cache-save job is missing or ambiguous')
    job = selected[0]
    need(job['run_id'] == expected['workflow_run'] and job['run_attempt'] == 1 and
         job['head_sha'] == TRANSPORT_SOURCE and job['status'] == 'completed' and job['conclusion'] == 'success',
         'Later cache-save job provenance differs')
    saved = [s for s in job['steps'] if s['name'] == 'Save built modules (also after a failure or timeout, so progress is kept)']
    need(len(saved) == 1 and saved[0]['status'] == 'completed' and saved[0]['conclusion'] == 'success', 'Later cache-save step did not pass')
    need(('Cache saved with key: '+CACHE_KEY) in read_pin(packet, origin['verify_job_log']).decode(), 'Later exact cache-save log missing')
    need('path: lean/.lake' in read_pin(packet, origin['verify_workflow']).decode(), 'Later original cache path differs')
    read_pin(packet, origin['artifacts_metadata'])

def original_replay_key(toolchain_text, object_path, trace_path):
    """Original verify.py replay_key; a genuine trace is required here."""
    h = hashlib.sha256(toolchain_text.strip().encode())
    with Path(object_path).open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''): h.update(block)
    h.update(Path(trace_path).read_bytes())
    return h.hexdigest()

def copy_regular(source, out, name, deadline):
    dest = Path(out).joinpath(*safe_rel(name).parts)
    dest.parent.mkdir(parents=True, exist_ok=True)
    need(not dest.exists() and not dest.is_symlink(), 'Output already exists')
    h, count = hashlib.sha256(), 0
    with Path(source).open('rb') as src, dest.open('xb') as dst:
        for block in iter(lambda: src.read(1 << 20), b''):
            need(time.monotonic() < deadline, 'Copy deadline exceeded')
            count += len(block); need(count <= MAX_FILE, 'Copied file grew beyond bound')
            h.update(block); dst.write(block)
    return {'path':name, 'bytes':count, 'sha256':h.hexdigest()}

def finish(out, result):
    """Index first, then commit the verdict. An interrupted finish cannot accept."""
    result_bytes = (json.dumps(result, indent=2, sort_keys=True)+'\n').encode()
    files = {}
    for p in sorted(Path(out).rglob('*')):
        need(not p.is_symlink(), 'Unexpected output symlink')
        if p.is_file() and p.name not in ('result.json','artifact_files.json'):
            data = p.read_bytes()
            files[p.relative_to(out).as_posix()] = {'bytes':len(data),'sha256':sha(data)}
    files['result.json'] = {'bytes':len(result_bytes),'sha256':sha(result_bytes)}
    save_json(Path(out)/'artifact_files.json', {'schema':1,'files':files})
    save_json(Path(out)/'result.json', result)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--packet', required=True, type=Path)
    ap.add_argument('--output', required=True, type=Path)
    ap.add_argument('--expected-inputs-sha', required=True)
    args = ap.parse_args()
    workspace = Path(os.environ['GITHUB_WORKSPACE']).absolute()
    packet, out = args.packet.absolute(), args.output.absolute()
    token = os.environ['GITHUB_RUN_ID']+'-'+os.environ['GITHUB_RUN_ATTEMPT']
    expected_out = Path(os.environ['RUNNER_TEMP'])/('serotine5-padded-cache-export-'+token)
    need(out == expected_out.absolute() and not out.exists() and not out.is_symlink(), 'Unsafe/reused output directory')
    regular(workspace, (packet.relative_to(workspace)/'inputs.json').as_posix())
    need(os.environ['GITHUB_REPOSITORY'] == 'taco-jpg/p196-algorithm', 'Wrong repository')
    need(os.environ['GITHUB_REF'] == 'refs/heads/research/serotine5-rank-certificate', 'Wrong finite publisher')
    out.mkdir(parents=True)
    result = {'schema':'p196-original-cache-export-result-v1','status':'COPY_NOT_ACCEPTED',
              'workflow_commit':os.environ['GITHUB_SHA'],'workflow_run':os.environ['GITHUB_RUN_ID'],
              'workflow_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'original_source_commit':SOURCE,
              'inputs_sha256':args.expected_inputs_sha,'expected_cache_key':CACHE_KEY,
              'accepted_transport':False,'accepted_modules':{},'observed_module_bindings':{},
              'proof_invocations':0,'compiler_invocations':0,'checker_invocations':0,
              'cache_records_fabricated':False,'new_mathematical_credit':False,'errors':[]}
    save_json(out/'result.json', result)
    try:
        plan, report, report_raw = check_packet(packet, args.expected_inputs_sha)
        need(plan['base_commit'] == 'f98bf49ee17b27b43eac1abc5da8835ca7191971', 'Wrong preparation base')
        result['proof_acceptance_origin'] = plan['proof_acceptance_origin']
        result['transport_cache_origin'] = plan['transport_cache_origin']
        for name, pin in plan['control_files'].items():
            write_bytes(out, 'controls/'+name, read_pin(packet, pin))
        write_bytes(out, 'controls/inputs.json', regular(packet, 'inputs.json').read_bytes())
        write_bytes(out, 'evidence/original_92af_verification.json', report_raw)
        write_bytes(out, 'evidence/verify_92af.py.txt', read_pin(packet, plan['original_verifier']))
        tc_raw = read_pin(packet, plan['toolchain_file'])
        write_bytes(out, 'evidence/lean-toolchain', tc_raw)
        for name, pin in plan['original_cache_origin'].items():
            if isinstance(pin, dict) and 'path' in pin:
                write_bytes(out, pin['path'], read_pin(packet, pin))
        for name, pin in plan['transport_cache_origin'].items():
            if isinstance(pin, dict) and 'path' in pin:
                write_bytes(out, pin['path'], read_pin(packet, pin))
        cache_state = {k:os.environ.get(v, '') for k,v in {
            'restore_outcome':'P196_RESTORE_OUTCOME','cache_hit':'P196_CACHE_HIT',
            'primary_key':'P196_CACHE_PRIMARY_KEY','matched_key':'P196_CACHE_MATCHED_KEY'}.items()}
        result['cache_restore'] = cache_state
        need(cache_state == {'restore_outcome':'success','cache_hit':'true','primary_key':CACHE_KEY,'matched_key':CACHE_KEY},
             'Exact cache restore not confirmed; no fallback is allowed')
        cache = workspace/'lean/.lake'
        ledger_path = regular(workspace, 'lean/.lake/kernel-replay-ok.json')
        ledger_raw = ledger_path.read_bytes(); ledger = json.loads(ledger_raw)
        need(isinstance(ledger, dict), 'Malformed original cache ledger')
        result['original_ledger'] = write_bytes(out, 'evidence/original-cache-kernel-replay-ok.json', ledger_raw)
        deadline = time.monotonic()+240
        total = 0
        for module in plan['import_order']:
            pin = plan['modules'][module]
            need(ledger.get(module) == pin['accepted_key'], 'Original ledger key mismatch: '+module)
            stem = module.replace('.', '/')
            source = read_pin(packet, {'path':pin['source_path'],'bytes':pin['source_bytes'],'sha256':pin['source_sha256']})
            source_record = write_bytes(out, 'sources/'+stem+'.lean', source)
            object_record = copy_regular(regular(cache, 'build/lib/lean/'+stem+'.olean'), out, 'objects/'+stem+'.olean', deadline)
            trace_record = copy_regular(regular(cache, 'build/lib/lean/'+stem+'.trace'), out, 'objects/'+stem+'.trace', deadline)
            total += len(source)+object_record['bytes']+trace_record['bytes']
            need(total <= MAX_EXPORT, 'Selected closure exceeds bounded size')
            actual_key = original_replay_key(tc_raw.decode(), out/object_record['path'], out/trace_record['path'])
            need(actual_key == pin['accepted_key'], 'Object/trace accepted-key mismatch: '+module)
            if module == FOUNDATION:
                observed = {'source_sha256':source_record['sha256'],'object_sha256':object_record['sha256'],
                            'object_bytes':object_record['bytes'],'trace_sha256':trace_record['sha256'],
                            'trace_bytes':trace_record['bytes'],'accepted_key':actual_key}
                need(observed == FOUNDATION_CONTEXT, 'Foundation differs from received original archive')
            result['observed_module_bindings'][module] = {'source':source_record,'object':object_record,
                'trace':trace_record,'accepted_key':actual_key,'imports':pin['imports'],
                'original_report_sha256':REPORT_SHA,'original_source_commit':SOURCE}
        need(sha(ledger_path.read_bytes()) == sha(ledger_raw), 'Original ledger changed during copy')
        need(len(result['observed_module_bindings']) == 11, 'Incomplete closure')
        result['cache_ledger_unchanged'] = True
        result['status'] = 'ORIGINAL_ACCEPTED_CLOSURE_COPIED'
        result['accepted_modules'] = dict(result['observed_module_bindings'])
        result['accepted_transport'] = True
    except Exception as exc:
        result['accepted_transport'] = False; result['accepted_modules'] = {}
        result['status'] = 'COPY_REJECTED_OR_CACHE_UNAVAILABLE'
        result['errors'].append({'type':type(exc).__name__,'message':str(exc)})
    try:
        finish(out, result)
    except Exception as exc:
        result['accepted_transport'] = False; result['accepted_modules'] = {}
        result['status'] = 'OUTPUT_FINALIZATION_FAILED'
        result['errors'].append({'type':type(exc).__name__,'message':str(exc)})
        save_json(out/'result.json', result)
    print(json.dumps({'status':result['status'],'accepted_transport':result['accepted_transport'],
                      'accepted_module_count':len(result['accepted_modules']),'errors':result['errors']}))
    return 0 if result['accepted_transport'] else 2

if __name__ == '__main__':
    sys.exit(main())
