#!/usr/bin/env python3
"""Read-only validation of the one original remaining17 artifact and a publisher literal repair.

This program does not import or execute a controller, invoke Lean/checker, access a
network, modify original evidence, or publish an acceptance. It reads the original
ZIP supplied by Root and authenticates it against the frozen candidate and carrier.
"""
import ast
import collections
import difflib
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

ROOT = Path('/workspace/scratch/ab208c869d0b')
BASE = ROOT / 'research_cache/verification_route/remaining17_controller'
OUT = Path(__file__).resolve().parent
ORIGINAL = ROOT / 'research_cache/remaining17_original_51885582318'
ZIP = Path('/tmp/p196-original-51885582318/P196_R91_Remaining17_Original_51885582318.zip')
CANDIDATE = '1efbc4ebe1314947cd805bffa62973dd2bcfcbbc'
CANDIDATE_TREE = '928ec75350a24913cfedbb27225caf72a4f5365c'
CARRIER = '17b2cf7b36f12dc5536cda75ca7510ac842755c3'
RUN = '51885582318'
REPORT_ROOT = 'reports/research/Serotine91Q16ReviewedClosure/51885582318_1'
RUNZIP = 'r91-q16-reviewed-closure-run/'
PREPZIP = 'r91-q16-reviewed-closure-prepare/'
PACKETZIP = PREPZIP + 'packet/'
ORIGINAL_RUN_DIR = '/home/runner/work/_temp/r91-q16-reviewed-closure-run'
COMPILER = '/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean'
CHECKER = '/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker'
PASS = 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS'
GATE_PASS = 'SEVENTEEN_MODULES_TWENTY_THREE_ENDPOINTS_PASS'
COUNTS = [2, 1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1]
STALE = [3, 2, 1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1]
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.S)

checks = []
zip_pins = {}
frozen_raw_pins = {}
publication_to_zip = {}
summaries = []
receipt_members = set()


def sha(b):
    return hashlib.sha256(b).hexdigest()


def pin(b):
    return {'bytes': len(b), 'sha256': sha(b),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def stable(j):
    return json.dumps(j, ensure_ascii=False, indent=2) + '\n'


def check(name, value):
    if not value:
        raise AssertionError(name)
    checks.append(name)


def eq(name, a, b):
    check(name, a == b)


def subset_pin(name, actual, expected):
    for k in ['bytes', 'sha256', 'git_blob']:
        if k in expected:
            eq(name + '/' + k, actual[k], expected[k])


def readraw(name, frozen_path):
    envelope = json.loads((BASE / 'remote/raw' / (name + '.response.json')).read_text())
    b = envelope['content'].encode()
    p = pin(b)
    eq('frozen-raw/' + frozen_path + '/git-envelope', p['git_blob'], envelope['sha'])
    subset_pin('frozen-raw/' + frozen_path, p, prior['payload_file_pins'][frozen_path])
    frozen_raw_pins[frozen_path] = p
    return b


def assignments(text):
    out = {}
    for node in ast.parse(text).body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name):
                    try:
                        out[target.id] = ast.literal_eval(node.value)
                    except (ValueError, TypeError):
                        pass
    return out


def audit_text(row):
    if row.get('audit_layout', 'batched') == 'interleaved':
        return row['audit_header'] + '\n'.join(
            example + '\n#print axioms ' + endpoint + '\n'
            for example, endpoint in zip(row['type_examples'], row['endpoints']))
    return row['audit_header'] + '\n'.join(row['type_examples']) + '\n' + ''.join(
        '#print axioms ' + endpoint + '\n' for endpoint in row['endpoints'])


def parse_axioms(label, text, endpoints):
    found = AXIOMS.findall(text)
    parsed = {n: [a.strip() for a in ax.split(',') if a.strip()] for n, ax in found}
    eq(label + '/exact-count', len(found), len(endpoints))
    eq(label + '/unique-count', len(parsed), len(endpoints))
    eq(label + '/endpoint-set', set(parsed), set(endpoints))
    eq(label + '/no-extra-output', AXIOMS.sub('', text).strip(), '')
    check(label + '/standard-only', all(set(a) <= ALLOWED for a in parsed.values()))
    check(label + '/no-sorry', 'sorryAx' not in text)
    return parsed


def current_zip_to_publication(name):
    if name.startswith(RUNZIP + 'work/'):
        return 'actual-files/' + name[len(RUNZIP + 'work/'):]
    if name.startswith(RUNZIP + 'modules/'):
        return name[len(RUNZIP):]
    if name in [RUNZIP + x for x in ['control.json', 'result.json', 'progress.json']]:
        return name[len(RUNZIP):]
    if name.startswith(PACKETZIP + 'provenance/'):
        return 'import-provenance/' + name[len(PACKETZIP + 'provenance/'):]
    direct = {
        PREPZIP + 'preparation.json': 'preparation.json',
        PACKETZIP + 'control.json': 'prepared-control.json',
        'r91-q16-reviewed-closure-preflight/result.json': 'preflight-result.json',
        'r91-q16-reviewed-closure-runtime-receipt.json': 'runtime-receipt.json',
    }
    return direct.get(name)


def member_text(z, name, preserve=False):
    b = z.read(name)
    subset_pin('reread/' + name, pin(b), zip_pins[name])
    if preserve:
        receipt_members.add(name)
    return b.decode('utf-8')


def member_json(z, name, preserve=False):
    return json.loads(member_text(z, name, preserve))


def native_records(z, label, module_dir, result, source_pin, object_pin, audit_pin,
                   reuse_pin, run_dir, expected_index, compile_endpoints=None):
    name = result['module']
    module_rel = name.replace('.', '/')
    work = run_dir + '/work'
    commands = [
        [COMPILER, '-DwarningAsError=true', '-j1', '-o', work + '/' + module_rel + '.olean',
         work + '/' + module_rel + '.lean'],
        [CHECKER, '-v', name],
        [COMPILER, '-DwarningAsError=true', '-j1', run_dir + '/modules/' +
         ('%02d-' % expected_index) + name.split('.')[-1] + '/ImportedAudit.lean'],
    ]
    eq(label + '/three-records', len(result['records']), 3)
    stage_data = []
    for stage, cmd, embedded in zip(['compile', 'replay', 'audit'], commands, result['records']):
        pref = label + '/' + stage
        path = module_dir + '/evidence/' + stage + '.json'
        log_path = module_dir + '/evidence/' + stage + '.log'
        record = member_json(z, path, True)
        log = member_text(z, log_path, True)
        eq(pref + '/embedded-exact', record, embedded)
        eq(pref + '/stage', record['stage'], stage)
        eq(pref + '/pass', record['status'], 'PASS')
        eq(pref + '/exit', record['exit_code'], 0)
        eq(pref + '/command', record['command'], cmd)
        eq(pref + '/cwd', record['cwd'], work)
        eq(pref + '/lean-path', record['LEAN_PATH'], work)
        eq(pref + '/threads', record['LEAN_NUM_THREADS'], '1')
        eq(pref + '/limits', record['limits'], LIMITS)
        eq(pref + '/source', record['source_sha256'], source_pin['sha256'])
        eq(pref + '/output-object', record['object_sha256'], object_pin['sha256'])
        eq(pref + '/object-bytes', record['object_bytes'], object_pin['bytes'])
        eq(pref + '/audit', record['audit_source_sha256'], audit_pin['sha256'])
        eq(pref + '/reuse', record['dependency_reuse_sha256'], reuse_pin['sha256'])
        eq(pref + '/log', record['log_sha256'], zip_pins[log_path]['sha256'])
        check(pref + '/bounded-time', isinstance(record['seconds'], (float, int)) and
              math.isfinite(record['seconds']) and 0 <= record['seconds'] <= LIMITS['wall_seconds'])
        if stage != 'compile':
            eq(pref + '/same-input-object', record['input_object_sha256'], object_pin['sha256'])
        else:
            check(pref + '/new-object-stage', 'input_object_sha256' not in record)
        if stage == 'replay':
            eq(pref + '/exact-output', log, 'replaying ' + name + '\n')
        elif stage == 'audit':
            eq(pref + '/axioms', parse_axioms(pref, log, result['endpoints']), result['axioms'])
        else:
            printed = result['endpoints'] if compile_endpoints is None else compile_endpoints
            check(pref + '/print-directives-within-public-audit', set(printed) <= set(result['endpoints']))
            eq(pref + '/source-print-directives', parse_axioms(pref, log, printed),
               {endpoint: result['axioms'][endpoint] for endpoint in printed})
        stage_data.append({'stage': stage, 'seconds': record['seconds'],
                           'receipt': zip_pins[path], 'log': zip_pins[log_path],
                           'zip_receipt_path': path, 'zip_log_path': log_path})
    return stage_data


OUT.mkdir(parents=True, exist_ok=True)
prior = json.loads((BASE / 'verification_local_controller_review.json').read_text())
publication_bytes = (ORIGINAL / 'publication-manifest.json').read_bytes()
publication = json.loads(publication_bytes)
root_result_bytes = (ORIGINAL / 'result.json').read_bytes()
root_result = json.loads(root_result_bytes)
candidate = json.loads((BASE / 'remote/commit.json').read_text())
eq('candidate/id', candidate['sha'], CANDIDATE)
eq('candidate/tree', candidate['tree']['sha'], CANDIDATE_TREE)
eq('candidate/ordered-parents', [x['sha'] for x in candidate['parents']], [
    'e9c3d7d9fa189165a308da7ac338a78fbd10252c',
    '7909d478aad02b15f79b18e3882adbdd68020ffc',
    '9935280138333b117c6479e099c149cf07e838ae'])

input_bytes = readraw('input', 'input.json')
manifest_bytes = readraw('manifest', 'payload_manifest.json')
publisher_bytes = readraw('publisher', 'publish_evidence.py')
driver_bytes = readraw('driver', 'q16_reviewed_closure_gate.py')
helper_bytes = readraw('helper', 'successor_gate.py')
spec, manifest = json.loads(input_bytes), json.loads(manifest_bytes)
publisher, driver, helper = (b.decode() for b in [publisher_bytes, driver_bytes, helper_bytes])
names = [r['module'] for r in spec['modules']]
endpoints = [e for r in spec['modules'] for e in r['endpoints']]
eq('scope/new-module-count', len(names), 17)
eq('scope/new-count-vector', spec['scope']['per_module_endpoint_counts'], COUNTS)
eq('scope/expanded-counts', [len(r['endpoints']) for r in spec['modules']], COUNTS)
eq('scope/new-endpoint-count', len(endpoints), 23)
eq('scope/unique-endpoints', len(set(endpoints)), 23)
eq('scope/new-native-count', spec['scope']['new_native_processes'], 51)
eq('scope/old-count', spec['scope']['old_module_count'], 36)
eq('scope/old-native', spec['scope']['old_native_processes'], 0)
eq('scope/closure', spec['scope']['project_import_closure_count'], 53)
eq('scope/staged', spec['scope']['staged_project_module_count'], 53)
eq('scope/no-provenance-only-staged', spec['scope']['staged_provenance_only'], [])
eq('publisher/exact-module-order', assignments(publisher)['MODULES'], names)
eq('driver/exact-module-order', assignments(driver)['MODULES'], names)
eq('helper/no-executed-native', assignments(helper)['NATIVE_PROCESSES'], 0)
eq('helper/standard-axioms', assignments(helper)['ALLOWED'], ALLOWED)

old_literal, new_literal = str(STALE), str(COUNTS)
eq('correction/unique-old-literal', publisher.count(old_literal), 1)
check('correction/old-literal-indexed', old_literal + '[index]' in publisher)
eq('correction/current-vector-is-old-tail', STALE[1:], COUNTS)
fixed_publisher = publisher.replace(old_literal, new_literal, 1)
eq('correction/exact-reversal', fixed_publisher.replace(new_literal, old_literal, 1), publisher)
eq('correction/exact-byte-removal', len(publisher_bytes) - len(fixed_publisher.encode()), 3)
old_ast, new_ast = ast.parse(publisher), ast.parse(fixed_publisher)
old_list_nodes = [n for n in ast.walk(old_ast) if isinstance(n, ast.List) and
                  all(isinstance(x, ast.Constant) and isinstance(x.value, int) for x in n.elts)
                  and [x.value for x in n.elts] == STALE]
eq('correction/single-ast-list', len(old_list_nodes), 1)
old_list_nodes[0].elts = old_list_nodes[0].elts[1:]
eq('correction/no-other-ast-change', ast.dump(old_ast, include_attributes=False),
   ast.dump(new_ast, include_attributes=False))
diff = ''.join(difflib.unified_diff(publisher.splitlines(keepends=True),
    fixed_publisher.splitlines(keepends=True), fromfile='original/publish_evidence.py',
    tofile='correction/publish_evidence.py'))
(OUT / 'publish_evidence.original.py').write_bytes(publisher_bytes)
(OUT / 'publish_evidence.endpoint_count_fix.py').write_text(fixed_publisher)
(OUT / 'PUBLISHER_COUNT_CORRECTION.diff').write_text(diff)

eq('original-publication/status-preserved', publication['status'], 'PUBLICATION_VALIDATION_FAILED')
eq('original-publication/native-gate-pass', publication['gate_status'], GATE_PASS)
eq('original-publication/source', publication['source_commit'], CANDIDATE)
eq('original-publication/run', str(publication['workflow_run']), RUN)
eq('original-publication/attempt', publication['workflow_attempt'], 1)
eq('original-publication/branch', publication['branch'],
   'research/serotine91-q16-reviewed-closure-verify-20261224')
eq('original-publication/accepted-empty', publication['accepted_modules'], [])
eq('original-publication/endpoints-empty', publication['accepted_endpoints'], [])
eq('original-publication/module-status-count', len(publication['module_statuses']), 17)
eq('original-publication/module-statuses', publication['module_statuses'],
   [{'module': n, 'status': PASS} for n in names])
eq('original-publication/error-count', len(publication['validation_errors']), 18)
eq('original-publication/first-error', publication['validation_errors'][0],
   {'module': names[0], 'error': "ValueError('Exact intended endpoint types differ')"})
eq('original-publication/following-errors', publication['validation_errors'][1:17],
   [{'module': n, 'error': "ValueError('A later module bypasses an incomplete earlier module')"}
    for n in names[1:]])
eq('original-publication/complete-error', publication['validation_errors'][-1],
   {'module': 'complete-run', 'error': "ValueError('Complete acceptance count differs')"})
eq('original-result/status', root_result['status'], GATE_PASS)
eq('original-result/source', root_result['source_commit'], CANDIDATE)
eq('original-result/run', str(root_result['workflow_run']), RUN)
eq('original-result/native-count', root_result['native_processes'], 51)
eq('original-result/old-compiles', root_result['dependency_compilations'], 0)
eq('original-result/old-replays', root_result['dependency_replays'], 0)
eq('original-result/endpoint-order', root_result['endpoints'], endpoints)
eq('original-result/accepted-count', len(root_result['accepted_modules']), 17)
subset_pin('original-result/carrier-pin', pin(root_result_bytes), publication['files']['result.json'])

zip_hash = hashlib.sha256()
with ZIP.open('rb') as f:
    while True:
        b = f.read(1024 * 1024)
        if not b:
            break
        zip_hash.update(b)
eq('original-zip/bytes', ZIP.stat().st_size, 72035663)
eq('original-zip/root-supplied-sha256', zip_hash.hexdigest(),
   'd76361947fadb094d9c89344c0347e383dd44b24ac84ad2bc3930de67dbe1101')

with zipfile.ZipFile(ZIP) as z:
    zi = z.infolist()
    eq('original-zip/unique-members', len({x.filename for x in zi}), len(zi))
    eq('original-zip/member-count', len(zi), 882)
    for info in zi:
        n = info.filename
        parts = PurePosixPath(n).parts
        check('zip-safe/' + n, not PurePosixPath(n).is_absolute() and '..' not in parts
              and '\\' not in n and not stat.S_ISLNK(info.external_attr >> 16))
        h = hashlib.sha256()
        g = hashlib.sha1(b'blob ' + str(info.file_size).encode() + b'\0')
        count = 0
        with z.open(info) as f:
            while True:
                b = f.read(256 * 1024)
                if not b:
                    break
                count += len(b)
                h.update(b)
                g.update(b)
        eq('zip-size/' + n, count, info.file_size)
        zip_pins[n] = {'bytes': count, 'sha256': h.hexdigest(), 'git_blob': g.hexdigest()}
        mapped = current_zip_to_publication(n)
        if mapped is not None:
            check('publication/map-unique/' + mapped, mapped not in publication_to_zip)
            publication_to_zip[mapped] = n

    frozen_pins = prior['payload_file_pins']
    eq('frozen-input/718-files', len(frozen_pins), 718)
    eq('frozen-input/717-manifest-members', len(manifest['files']), 717)
    eq('frozen-input/manifest-membership', set(manifest['files']),
       set(frozen_pins) - {'payload_manifest.json'})
    for n, p in frozen_pins.items():
        subset_pin('frozen-input/carrier/' + n, p, publication['files']['frozen-input/' + n])
        if n != 'payload_manifest.json':
            subset_pin('frozen-input/manifest/' + n, p, manifest['files'][n])
    eq('publication/complete-files-accounted', set(publication['files']),
       {'frozen-input/' + n for n in frozen_pins} | set(publication_to_zip))
    for rel, zn in publication_to_zip.items():
        subset_pin('publication/zip/' + rel, zip_pins[zn], publication['files'][rel])
    eq('original-result/zip-exact', z.read(RUNZIP + 'result.json'), root_result_bytes)

    control_path = PACKETZIP + 'control.json'
    control = member_json(z, control_path, True)
    control_pin = zip_pins[control_path]
    eq('control/run-copy-bytes', z.read(RUNZIP + 'control.json'), z.read(control_path))
    receipt_members.add(RUNZIP + 'control.json')
    receipt_members.add(RUNZIP + 'result.json')
    eq('control/full-36-original-map', control['dependencies'], prior['expected_prepared_dependencies'])
    eq('control/36-count', len(control['dependencies']), 36)
    eq('control/17-modules', len(control['modules']), 17)
    eq('control/old-compiles', control['dependency_compilations'], 0)
    eq('control/old-replays', control['dependency_replays'], 0)
    for k in ['toolchain', 'checker_commit', 'runtime']:
        eq('control/accepted-' + k, control[k], spec[k])
    for rel, p in control['files'].items():
        zn = PACKETZIP + rel
        check('prepared-file/present/' + rel, zn in zip_pins)
        subset_pin('prepared-file/' + rel, zip_pins[zn], p)
    eq('prepared-file/count', len(control['files']), 594)

    preparation = member_json(z, PREPZIP + 'preparation.json', True)
    eq('preparation/status', preparation['status'], 'EXACT_Q16_REVIEWED_CLOSURE_PACKET_PREPARED_NO_NATIVE_EXECUTION')
    eq('preparation/native-zero', preparation['native_processes'], 0)
    eq('preparation/source', preparation['source_commit'], CANDIDATE)
    eq('preparation/control', preparation['control_sha256'], control_pin['sha256'])
    eq('preparation/manifest', preparation['payload_manifest_sha256'], sha(manifest_bytes))
    eq('preparation/old-map', preparation['dependencies'], control['dependencies'])
    eq('preparation/module-order', preparation['modules'], names)

    runtime = member_json(z, 'r91-q16-reviewed-closure-runtime-receipt.json', True)
    eq('runtime/status', runtime['status'], 'EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH')
    for k in ['native_processes_launched', 'runtime_builds', 'p196_compilations', 'p196_replays', 'proof_acceptance_credit']:
        eq('runtime/' + k, runtime[k], 0)
    for k in ['export_receipt_sha256', 'manifest_sha256']:
        eq('runtime/' + k, runtime[k], spec['runtime'][k])
    eq('runtime/artifact', runtime['artifact_id'], 17786433755)
    eq('runtime/source-workflow', str(runtime['workflow_run']), '51633588102')
    eq('runtime/artifact-sha', runtime['artifact_sha256'], '5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8')
    eq('runtime/bundle-sha', runtime['bundle_sha256'], '0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80')
    eq('runtime/destination', runtime['destination'], '/workspace/scratch/ffba608bf883/native_runtime')
    eq('runtime/records', runtime['records_verified'], 5145)
    eq('runtime/regular-files', runtime['regular_files_verified'], 4672)
    eq('runtime/prior-catalogue-failure-preserved', runtime['source_workflow_catalogue_failure_preserved'], True)
    preflight = member_json(z, 'r91-q16-reviewed-closure-preflight/result.json', True)
    eq('preflight/status', preflight['status'], 'PREPARED_ONLY')
    eq('preflight/modules', preflight['modules'], names)
    eq('preflight/endpoints', preflight['endpoints'], endpoints)
    eq('preflight/native-zero', preflight['native_processes'], 0)
    eq('preflight/accepted-empty', preflight['accepted_modules'], [])
    progress = member_json(z, RUNZIP + 'progress.json', True)
    eq('progress/status', progress['status'], 'ALL_MODULES_ACCEPTED')
    eq('progress/completed', len(progress['accepted_modules']), 17)
    eq('progress/next-none', progress['next_module'], None)
    eq('progress/native-count', progress['native_processes'], 51)

    all_modules = set(control['dependencies']) | set(names)
    actual_source_modules = {n[len(RUNZIP + 'work/'): -len('.lean')].replace('/', '.')
                             for n in zip_pins if n.startswith(RUNZIP + 'work/') and n.endswith('.lean')}
    actual_object_modules = {n[len(RUNZIP + 'work/'): -len('.olean')].replace('/', '.')
                             for n in zip_pins if n.startswith(RUNZIP + 'work/') and n.endswith('.olean')}
    eq('closure/53-unique', len(all_modules), 53)
    eq('closure/source-members', actual_source_modules, all_modules)
    eq('closure/object-members', actual_object_modules, all_modules)
    for name, dep in control['dependencies'].items():
        rel = name.replace('.', '/')
        for ext, key in [('.lean', 'source_sha256'), ('.olean', 'object_sha256'), ('.trace', 'trace_sha256')]:
            if key in dep:
                rp, pp = RUNZIP + 'work/' + rel + ext, PACKETZIP + 'work/' + rel + ext
                eq('old-import/' + name + ext + '/original', zip_pins[rp]['sha256'], dep[key])
                eq('old-import/' + name + ext + '/copy', zip_pins[rp], zip_pins[pp])

    # The accepted IncomingEleventh is original batch index zero, with the whole
    # eighteen-module/twenty-six-type/thirty-five-old-import context retained.
    prefix = spec['incoming_eleventh_acceptances'][0]
    pbase = PACKETZIP + 'provenance/remaining17-original-incoming-eleventh-acceptance/ElevenSixFourteenIncomingEleventh/'
    eq('prefix/restoration-mode', prefix['required_restoration_mode'], 'ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX')
    eq('prefix/original-index', prefix['original_batch_index'], 0)
    eq('prefix/original-context-count', prefix['original_expected_module_count'], 18)
    eq('prefix/original-old-count', prefix['expected_original_dependency_count'], 35)
    eq('prefix/one-accepted', prefix['accepted_original_prefix_count'], 1)
    prefix_paths = {}
    for rel, descriptor in prefix['files'].items():
        prefix_paths[pbase + rel] = descriptor
    for rel, descriptor in prefix['module_files'].items():
        prefix_paths[pbase + prefix['folder'] + '/' + rel] = descriptor
    modrel = prefix['module'].replace('.', '/')
    prefix_paths[pbase + 'material/' + modrel + '.lean'] = prefix['source']
    prefix_paths[pbase + 'material/' + modrel + '.olean'] = prefix['object']
    prefix_paths[pbase + 'root-result.json'] = prefix['original_root_result']
    eq('prefix/raw-sixteen', len(prefix_paths), 16)
    old_publication = member_json(z, pbase + 'publication-manifest.json', True)
    for zn, descriptor in prefix_paths.items():
        subset_pin('prefix/raw/' + zn, zip_pins[zn], descriptor)
        eq('prefix/raw-carrier/' + zn, descriptor['commit'], prefix['carrier_commit'])
        check('prefix/raw-root/' + zn, descriptor['path'].startswith(prefix['publication_root'] + '/'))
        rel = descriptor['path'][len(prefix['publication_root']) + 1:]
        if rel != 'publication-manifest.json':
            subset_pin('prefix/original-manifest/' + rel, zip_pins[zn], old_publication['files'][rel])
        if not zn.endswith('.olean'):
            receipt_members.add(zn)
    old_control = member_json(z, pbase + 'control.json', True)
    old_root = member_json(z, pbase + 'root-result.json', True)
    old_result_path = pbase + prefix['folder'] + '/result.json'
    old_result = member_json(z, old_result_path, True)
    old_module_dir = pbase + prefix['folder']
    old_reuse_path = old_module_dir + '/evidence/dependency-reuse.json'
    old_reuse = member_json(z, old_reuse_path, True)
    eq('prefix/whole-original-order', [r['module'] for r in old_control['modules']], prefix['original_module_order'])
    eq('prefix/whole-original-count-vector', [len(r['endpoints']) for r in old_control['modules']], STALE)
    eq('prefix/whole-original-type-count', sum(len(r['endpoints']) for r in old_control['modules']), 26)
    eq('prefix/exact-original-dependencies', old_control['dependencies'], prefix['original_dependencies'])
    eq('prefix/exact-35-count', len(old_control['dependencies']), 35)
    eq('prefix/current-union', {k:v for k,v in control['dependencies'].items() if k != prefix['module']}, old_control['dependencies'])
    eq('prefix/original-failed-root', old_root['status'], 'FAILED')
    eq('prefix/original-failed-publication', old_publication['status'], 'FAILED')
    eq('prefix/root-one-accepted', len(old_root['accepted_modules']), 1)
    eq('prefix/publication-one-accepted', len(old_publication['accepted_modules']), 1)
    eq('prefix/original-source-commit', old_root['source_commit'], prefix['source_commit'])
    eq('prefix/original-run', str(old_root['workflow_run']), str(prefix['workflow_run']))
    eq('prefix/original-module-pass', old_result['status'], PASS)
    eq('prefix/original-module', old_result['module'], prefix['module'])
    eq('prefix/original-endpoints', old_result['endpoints'], prefix['expected_endpoints'])
    eq('prefix/original-types', old_result['explicit_type_examples'], prefix['expected_type_examples'])
    eq('prefix/original-full3', old_result['full_type_examples'], 3)
    eq('prefix/original-native3', old_result['native_processes'], 3)
    eq('prefix/original-old-native0', [old_result['dependency_compilations'], old_result['dependency_replays']], [0,0])
    eq('prefix/original-control-sha', old_result['control_sha256'], zip_pins[pbase + 'control.json']['sha256'])
    eq('prefix/original-control-row', member_json(z, old_module_dir + '/evidence/control.json', True), old_control['modules'][0])
    eq('prefix/old-reuse-map', old_reuse['original_dependencies'], old_control['dependencies'])
    eq('prefix/old-reuse-prior', old_reuse['accepted_prior_targets'], [])
    eq('prefix/old-reuse-native0', [old_reuse['dependency_compilations'], old_reuse['dependency_replays']], [0,0])
    old_audit = member_text(z, old_module_dir + '/ImportedAudit.lean', True)
    eq('prefix/expanded-audit', old_audit, audit_text(old_control['modules'][0]))
    eq('prefix/current-source', zip_pins[RUNZIP + 'work/' + modrel + '.lean'], zip_pins[pbase + 'material/' + modrel + '.lean'])
    eq('prefix/current-object', zip_pins[RUNZIP + 'work/' + modrel + '.olean'], zip_pins[pbase + 'material/' + modrel + '.olean'])
    prefix_stages = native_records(z, 'prefix/original-stages', old_module_dir, old_result,
        zip_pins[pbase + 'material/' + modrel + '.lean'], zip_pins[pbase + 'material/' + modrel + '.olean'],
        zip_pins[old_module_dir + '/ImportedAudit.lean'], zip_pins[old_reuse_path], ORIGINAL_RUN_DIR, 0)
    prefix_native_root_row = dict(old_root['accepted_modules'][0])
    prefix_native_root_row.pop('result_path', None)
    prefix_native_root_row.pop('result_sha256', None)
    eq('prefix/root-embedded-module', prefix_native_root_row, old_result)
    eq('prefix/root-embedded-module-result-pin', old_root['accepted_modules'][0]['result_sha256'], zip_pins[old_result_path]['sha256'])

    accepted_prior = []
    mismatch_rows = []
    for i, (row, prepared_row, embedded) in enumerate(zip(spec['modules'], control['modules'], root_result['accepted_modules'])):
        name = row['module']
        label = 'module/%02d/' % i + name.split('.')[-1]
        folder = 'modules/' + ('%02d-' % i) + name.split('.')[-1]
        module_dir = RUNZIP + folder
        result_path = module_dir + '/result.json'
        result = member_json(z, result_path, True)
        result_pin = zip_pins[result_path]
        eq(label + '/status', result['status'], PASS)
        eq(label + '/name', result['module'], name)
        eq(label + '/source-commit', result['source_commit'], CANDIDATE)
        eq(label + '/run', str(result['workflow_run']), RUN)
        eq(label + '/endpoints', result['endpoints'], row['endpoints'])
        eq(label + '/complete-type-examples', result['explicit_type_examples'], row['type_examples'])
        eq(label + '/full-count', result['full_type_examples'], COUNTS[i])
        eq(label + '/corrected-count-literal', len(result['endpoints']), COUNTS[i])
        eq(label + '/native3', result['native_processes'], 3)
        eq(label + '/old-compiles0', result['dependency_compilations'], 0)
        eq(label + '/old-replays0', result['dependency_replays'], 0)
        eq(label + '/control-sha', result['control_sha256'], control_pin['sha256'])
        eq(label + '/driver-sha', result['driver_sha256'], sha(driver_bytes))
        eq(label + '/original-source-owner', result['original_source_commit'], row['source']['original_commit'])
        eq(label + '/module-control', member_json(z, module_dir + '/evidence/control.json', True), prepared_row)
        for k in ['module','imports','endpoints','type_examples','audit_header']:
            eq(label + '/frozen-' + k, prepared_row[k], row[k])
        eq(label + '/audit-layout', prepared_row.get('audit_layout','batched'), row.get('audit_layout','batched'))
        eq(label + '/prepared-source-hash', prepared_row['source_sha256'], row['source']['sha256'])
        eq(label + '/prepared-source-bytes', prepared_row['source_bytes'], row['source']['bytes'])
        eq(label + '/prepared-source-owner', prepared_row['original_source_commit'], row['source']['original_commit'])
        eq(label + '/prepared-audit-hash', prepared_row['audit_sha256'], row['audit']['sha256'])
        eq(label + '/prepared-audit-bytes', prepared_row['audit_bytes'], row['audit']['bytes'])
        eq(label + '/prepared-audit-path', prepared_row['audit_path'], row['audit_path'])
        source_rel = name.replace('.', '/') + '.lean'
        object_rel = name.replace('.', '/') + '.olean'
        sp = RUNZIP + 'work/' + source_rel
        op = RUNZIP + 'work/' + object_rel
        ap = module_dir + '/ImportedAudit.lean'
        rp = module_dir + '/evidence/dependency-reuse.json'
        source_text = member_text(z, sp, True)
        subset_pin(label + '/source-actual', zip_pins[sp], row['source'])
        subset_pin(label + '/source-frozen-file', zip_pins[sp], frozen_pins[row['source']['path']])
        eq(label + '/prepared-source-copy', zip_pins[sp], zip_pins[PACKETZIP + 'work/' + source_rel])
        imports = re.findall(r'^import\s+(\S+)\s*$', source_text, re.M)
        eq(label + '/literal-imports', imports, row['imports'])
        check(label + '/topological-imports', all(x in control['dependencies'] or x in names[:i] for x in imports))
        eq(label + '/result-source', result['source_sha256'], zip_pins[sp]['sha256'])
        eq(label + '/result-object', result['object_sha256'], zip_pins[op]['sha256'])
        eq(label + '/result-object-bytes', result['object_bytes'], zip_pins[op]['bytes'])
        audit = member_text(z, ap, True)
        eq(label + '/full-expanded-audit', audit, audit_text(row))
        subset_pin(label + '/audit-owner', zip_pins[ap], row['audit'])
        subset_pin(label + '/audit-frozen-file', zip_pins[ap], frozen_pins[row['audit_path']])
        eq(label + '/prepared-audit-copy', zip_pins[ap], zip_pins[PACKETZIP + row['audit_path']])
        eq(label + '/result-audit', result['audit_sha256'], zip_pins[ap]['sha256'])
        reuse = member_json(z, rp, True)
        eq(label + '/reuse-old-map', reuse['original_dependencies'], control['dependencies'])
        eq(label + '/reuse-prior-exact', reuse['accepted_prior_targets'], accepted_prior)
        eq(label + '/reuse-zero-old-native', [reuse['dependency_compilations'], reuse['dependency_replays']], [0,0])
        compile_directives = re.findall(r'^\s*#print axioms\s+(\S+)', source_text, re.M)
        compile_endpoints = [endpoint if endpoint.startswith('P196.') else name + '.' + endpoint
                             for endpoint in compile_directives]
        stage_data = native_records(z, label, module_dir, result, zip_pins[sp], zip_pins[op],
                                    zip_pins[ap], zip_pins[rp], ORIGINAL_RUN_DIR, i, compile_endpoints)
        original_embedded = dict(embedded)
        eq(label + '/root-result-path', original_embedded.pop('result_path'), folder + '/result.json')
        eq(label + '/root-result-pin', original_embedded.pop('result_sha256'), result_pin['sha256'])
        eq(label + '/root-result-exact', original_embedded, result)
        eq(label + '/progress-result-exact', progress['accepted_modules'][i], embedded)
        summary = {'module': name, 'source_sha256': result['source_sha256'],
                   'object_sha256': result['object_sha256'], 'result_sha256': result_pin['sha256']}
        accepted_prior.append(summary)
        other_guard_parts = (result['endpoints'] == row['endpoints'] and
            result['explicit_type_examples'] == row['type_examples'] and
            result['full_type_examples'] == len(row['endpoints']))
        check(label + '/all-other-original-endpoint-guard-parts', other_guard_parts)
        mismatch_rows.append({'index': i, 'module': name, 'stale_count': STALE[i],
            'actual_count': len(result['endpoints']), 'corrected_count': COUNTS[i],
            'original_literal_would_pass_in_isolation': len(result['endpoints']) == STALE[i],
            'all_other_endpoint_guard_parts_pass': other_guard_parts})
        summaries.append({**summary, 'original_batch_index': i, 'original_batch_count': 17,
            'endpoints': row['endpoints'], 'full_type_examples': row['type_examples'],
            'audit_header': row['audit_header'], 'audit_layout': row.get('audit_layout','batched'),
            'imports': row['imports'], 'source': zip_pins[sp], 'object': zip_pins[op],
            'audit': zip_pins[ap], 'result': result_pin, 'stages': stage_data,
            'source_zip_path': sp, 'object_zip_path': op, 'audit_zip_path': ap,
            'result_zip_path': result_path, 'dependency_reuse': zip_pins[rp],
            'prior_accepted_count': i, 'original_module_status': result['status'],
            'native_processes': 3, 'old_native_processes': 0,
            'axioms': result['axioms'], 'control_sha256': result['control_sha256'],
            'source_owner_commit': row['source']['original_commit'],
            'recovery_validation': 'PASS_FROM_UNCHANGED_ORIGINAL_BYTES_PUBLICATION_PENDING_ROOT_REVIEW'})

    eq('complete/new-stages', sum(x['native_processes'] for x in summaries), 51)
    eq('complete/new-endpoints', sum(len(x['endpoints']) for x in summaries), 23)
    eq('complete/validated-prior-count', len(accepted_prior), 17)
    eq('complete/original-first-failure-explained', mismatch_rows[0]['stale_count'], 3)
    eq('complete/original-first-count-is-two', mismatch_rows[0]['actual_count'], 2)
    eq('complete/original-first-other-guards-pass', mismatch_rows[0]['all_other_endpoint_guard_parts_pass'], True)

    # Text-only custody for Root's review/checkpoint. The original ZIP keeps all
    # binary objects; no second provider download or broad filesystem extraction.
    text_receipts = {'schema': 'p196-remaining17-original-text-custody-v1',
        'candidate': CANDIDATE, 'carrier': CARRIER, 'workflow_run': RUN,
        'zip': {'path': str(ZIP), 'bytes': ZIP.stat().st_size, 'sha256': zip_hash.hexdigest()},
        'original_publication_manifest': publication_bytes.decode(),
        'files': {n: {'pin': zip_pins[n], 'content': z.read(n).decode('utf-8')}
                  for n in sorted(receipt_members)}}
    text_path = Path('/tmp/p196-remaining17-independent-review/ORIGINAL_TEXT_RECEIPTS.json')
    text_path.parent.mkdir(parents=True, exist_ok=True)
    text_path.write_text(stable(text_receipts))

report = {
    'schema': 'p196-remaining17-original-independent-review-v1',
    'status': 'PASS_ORIGINAL_17_MODULES_23_FULL_TYPES_51_STAGES_COUNT_LITERAL_CORRECTION_PENDING_ROOT_REVIEW',
    'reviewer': '/root/verification_route',
    'roles': {'provider_download_and_original_collection': '/root',
              'independent_receipt_validation_and_literal_correction': '/root/verification_route',
              'correction_review_and_any_recovery_publication': '/root'},
    'candidate': CANDIDATE, 'candidate_tree': CANDIDATE_TREE,
    'carrier': CARRIER, 'report_root': REPORT_ROOT, 'workflow_run': RUN, 'workflow_attempt': 1,
    'provider_artifact_id': 17886734594,
    'original_zip': {'path': str(ZIP), 'bytes': ZIP.stat().st_size, 'sha256': zip_hash.hexdigest(),
                     'library_file': 'libfile_ea77f12abfc8819181ad85f22184c653', 'library_version': 0,
                     'member_count': len(zip_pins), 'new_downloads_by_reviewer': 0},
    'original_publication': {'status': publication['status'], 'pin': pin(publication_bytes),
        'accepted_modules': [], 'accepted_endpoints': [], 'validation_errors': publication['validation_errors'],
        'preserved_without_edits': True},
    'original_gate_result': {'status': root_result['status'], 'pin': pin(root_result_bytes),
        'new_modules': 17, 'full_types': 23, 'native_stages': 51, 'old_native_stages': 0},
    'correction': {'original_file': 'publish_evidence.original.py', 'corrected_file': 'publish_evidence.endpoint_count_fix.py',
        'original_pin': pin(publisher_bytes), 'corrected_pin': pin(fixed_publisher.encode()),
        'diff_file': 'PUBLISHER_COUNT_CORRECTION.diff', 'diff_pin': pin(diff.encode()),
        'old_literal': STALE, 'new_literal': COUNTS, 'changed_literals': 1,
        'removed_bytes': 3, 'ast_only_change': 'Remove the obsolete leading integer 3 from the indexed endpoint-count list.',
        'exact_inverse_verified': True, 'original_failed_guard': 'Exact intended endpoint types differ',
        'cause': 'The publisher retained the original18 count vector after accepted IncomingEleventh index0 was removed from the current17 target list.',
        'first_module_actual_count': 2, 'first_module_stale_expected_count': 3,
        'preceding_controller_review_limitation': 'The earlier independent controller review missed this stale publisher literal. This report corrects that validation gap explicitly.',
        'source_proof_audit_runtime_native_changes': 0,
        'executed_corrected_publisher': False, 'recovery_publication_performed': False},
    'scope': spec['scope'], 'frozen_raw_candidate_files': frozen_raw_pins,
    'frozen_payload_files_authenticated_by_prior_candidate_pins': 718,
    'current_carrier_files_independently_hashed_from_original_zip': len(publication_to_zip),
    'all_carrier_file_pin_count': len(publication['files']),
    'prepared_control': control_pin, 'original_dependencies': control['dependencies'],
    'runtime_receipt': zip_pins['r91-q16-reviewed-closure-runtime-receipt.json'],
    'accepted_incoming_eleventh_original_context': {
        'mode': prefix['required_restoration_mode'], 'carrier': prefix['carrier_commit'],
        'source_commit': prefix['source_commit'], 'workflow_run': prefix['workflow_run'],
        'original_module_count': 18, 'original_full_type_count': 26, 'original_dependency_count': 35,
        'accepted_original_prefix_count': 1, 'original_batch_index': 0,
        'original_root_status': old_root['status'], 'original_publication_status': old_publication['status'],
        'original_root_native_processes': old_root['native_processes'],
        'current_restoration_only_native_processes': 0,
        'raw_sixteen_pins': {n: zip_pins[n] for n in prefix_paths}, 'original_three_stages': prefix_stages},
    'endpoint_count_diagnosis': mismatch_rows,
    'validated_original_modules': summaries,
    'publication_file_to_zip_member': publication_to_zip,
    'original_zip_member_pins': zip_pins,
    'text_custody': {'path': str(text_path), 'pin': pin(text_path.read_bytes()), 'file_count': len(receipt_members)},
    'review_actions': {'native_executions': 0, 'old_dependency_rebuilds': 0, 'provider_downloads': 0,
                       'controller_executions': 0, 'source_or_proof_edits': 0, 'ref_changes': 0,
                       'original_evidence_modifications': 0},
    'checks_passed': len(checks), 'checks': checks,
    'findings': [
        'All17 original module results and all51 original stage receipts bind the exact frozen source, complete audit and same emitted object.',
        'All23 endpoint names and complete type examples match the frozen candidate byte-for-byte.',
        'All36 old imports are identical copies, with zero old compilation/replay; the original18/full26 IncomingEleventh prefix context remains intact.',
        'Each current module binds exactly its earlier validated target prefix; no later module bypasses an earlier source/object/result binding.',
        'The original publisher failure is an endpoint-count-vector error. The separate one-literal correction retains every other validation guard.',
        'The original manifest still records zero publisher acceptances. Canonical recovery publication and acceptance remain Root-owned after review.',
    ],
}
(OUT / 'independent_original_review.json').write_text(stable(report))
(OUT / 'CHECKPOINT_SUMMARY.json').write_text(stable({
    'status': report['status'], 'checks_passed': len(checks), 'candidate': CANDIDATE,
    'carrier': CARRIER, 'workflow_run': RUN, 'validated_original_modules': 17,
    'validated_full_types': 23, 'validated_original_stages': 51, 'old_native_stages': 0,
    'report': pin((OUT / 'independent_original_review.json').read_bytes()),
    'program': pin(Path(__file__).read_bytes()), 'correction': report['correction'],
    'text_custody': report['text_custody']}))
print(json.dumps({'status': report['status'], 'checks_passed': len(checks),
    'report': pin((OUT / 'independent_original_review.json').read_bytes()),
    'program': pin(Path(__file__).read_bytes()), 'text_custody': report['text_custody'],
    'corrected_publisher': report['correction']['corrected_pin']}, ensure_ascii=False))
