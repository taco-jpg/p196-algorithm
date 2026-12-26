#!/usr/bin/env python3
"""One-acquisition hosted custody for one exact completed original proof archive.

The validator reads original evidence as data and never imports payload code.
No subprocess, compiler, checker, object replay, or acceptance mutation occurs.
Network use is restricted to exact original metadata, one artifact acquisition,
content-addressed Git custody and atomic CAS of the dedicated collector branch.
"""
import hashlib
import io
import json
import math
import re
import stat
import zipfile

CHECKS = []
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.S)

def require(condition, label):
    if not condition:
        raise ValueError(label)
    CHECKS.append(label)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def pin(raw):
    return {'bytes': len(raw), 'sha256': digest(raw),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def exact_pin(raw, expected, label):
    actual = pin(raw)
    require(all(actual[key] == expected[key] for key in expected), label)
    return actual

def parse_json(raw):
    def unique_pairs(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError('Duplicate JSON key')
            result[key] = value
        return result
    def invalid_constant(value):
        raise ValueError('Non-finite JSON number')
    return json.loads(raw.decode('utf-8'), object_pairs_hook=unique_pairs,
                      parse_constant=invalid_constant)

_STRING = re.compile(r'"(?:\\.|[^"\\])*"', re.S)


def strip(src):
    """Remove nested comments and strings, preserving comment newlines."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        candidates = ((src.find(t, i), t) for t in (("/-", "-/") if depth else ("/-", "--", '"')))
        j, token = min(((p, t) for p, t in candidates if p >= 0), default=(n, None))
        out.append("\n" * src.count("\n", i, j) if depth else src[i:j])
        if token is None: break
        i = j + len(token)
        if token == "/-": depth += 1
        elif depth: depth -= 1
        elif token == '"':
            string = _STRING.match(src, j)
            out.append('""'); i = string.end() if string else n
        else:  # line comment
            j = src.find("\n", i); i = n if j < 0 else j; continue
    return "".join(out)


BANNED = re.compile(r"(?<![\w.'])(sorry|admit|native_decide)(?![\w'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s", re.M)
# The independent kernel replay remains the real guard against bypasses.
META = re.compile(r"set_option\s+debug\.|(?<![\w.'])(run_cmd|run_elab|run_meta|addDecl|addAndCompile|"
                  r"implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)"
                  r"(?![\w'])|@\[\s*extern", re.M)


def banned_matches(src):
    # Large generated certificates contain no candidate tokens. Native substring
    # search avoids running an anchored, Unicode-aware regex over megabytes of data.
    return BANNED.finditer(src) if any(t in src for t in ("sorry", "admit", "native_decide", "axiom")) else ()


def meta_matches(src):
    tokens = ("debug.", "run_cmd", "run_elab", "run_meta", "addDecl", "addAndCompile", "implemented_by",
              "unsafe", "modifyEnv", "setEnv", "initialize", "elab", "#eval", "extern")
    return META.finditer(src) if any(t in src for t in tokens) else ()


def imports(src):
    """Return imported module names after removing comments and strings."""
    return [m for line in re.findall(r"^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)", strip(src), re.M)
            for m in line.split()]

def parse_axioms(text, expected, exact_output=True):
    found = AXIOMS.findall(text)
    parsed = {name: [a.strip() for a in axioms.split(',') if a.strip()] for name, axioms in found}
    require(len(found) == len(expected) == len(parsed) and set(parsed) == set(expected),
            'Missing, duplicate, or unexpected imported endpoint audit')
    require(not any(set(axioms) - ALLOWED for axioms in parsed.values()), 'Forbidden endpoint axiom')
    if exact_output:
        require(not AXIOMS.sub('', text).strip(), 'Unexpected imported audit output')
    return parsed


def validate_source(data, expected_imports):
    text = data.decode('utf-8')
    clean = strip(text)
    forbidden = [m.group(0) for m in banned_matches(clean)] + [m.group(0) for m in meta_matches(clean)]
    require(not forbidden, 'Canonical source policy')
    require(imports(text) == expected_imports, 'Exact ordered source imports')

class OriginalArchive:
    def __init__(self, archive_bytes, cfg):
        self.raw = archive_bytes
        self.cfg = cfg
        self.files = {}
        self.inventory = []
        exact_pin(archive_bytes, {key: cfg['original_artifact'][key]
                                 for key in ('bytes', 'sha256')}, 'Exact original archive')
        z = zipfile.ZipFile(io.BytesIO(archive_bytes))
        infos = z.infolist()
        require(0 < len(infos) <= cfg['maximum_zip_members'], 'Bounded ZIP member count')
        seen, files, directories = set(), set(), set()
        size_sum = 0
        root = cfg['original_prefix']
        allowed_roots = {root + suffix for suffix in
                         ('-prepare', '-preflight', '-run', '-runtime-receipt.json',
                          '-prepare.log', '-preflight.log', '-runtime.log',
                          '-gate.log', '-job-outcomes.json')}
        for info in infos:
            name = info.filename
            path = name[:-1] if info.is_dir() else name
            require(path and re.fullmatch(r'[A-Za-z0-9_.\-/]+', path) is not None,
                    'Safe ZIP name ' + str(len(self.inventory)))
            parts = path.split('/')
            require(not name.startswith('/') and all(p not in ('', '.', '..', '.git') for p in parts),
                    'Relative non-traversing ZIP name ' + path)
            require(parts[0] in allowed_roots, 'Exact original top-level ZIP root ' + path)
            key = path.casefold()
            require(key not in seen, 'No duplicate or case-colliding ZIP path ' + path)
            seen.add(key)
            kind = stat.S_IFMT(info.external_attr >> 16)
            require(not (info.flag_bits & 1), 'No encrypted ZIP entry ' + path)
            require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                    'Supported ZIP compression ' + path)
            require(kind in ((0, stat.S_IFDIR) if info.is_dir() else (0, stat.S_IFREG)),
                    'Only regular files or directories ' + path)
            require(0 <= info.file_size <= cfg['maximum_member_bytes'],
                    'Bounded ZIP member size ' + path)
            size_sum += info.file_size
            require(size_sum <= cfg['maximum_uncompressed_bytes'], 'Bounded total expanded archive')
            if info.is_dir():
                require(info.file_size == 0, 'Empty ZIP directory entry ' + path)
                directories.add(path)
                self.inventory.append({'path': name, 'kind': 'directory', 'bytes': 0,
                                       'crc32': '%08x' % info.CRC})
            else:
                raw = z.read(info)  # Complete reads also verify each original CRC.
                require(len(raw) == info.file_size, 'Complete ZIP member ' + path)
                files.add(path)
                self.files[path] = raw
                self.inventory.append({'path': path, 'kind': 'file', **pin(raw),
                                       'crc32': '%08x' % info.CRC,
                                       'compressed_bytes': info.compress_size})
        for path in files | directories:
            require(all('/'.join(path.split('/')[:i]) not in files
                        for i in range(1, len(path.split('/')))),
                    'No file-directory prefix collision ' + path)
        z.close()
        require(len(self.files) > 0, 'Original archive contains actual files')
        self.total_expanded_bytes = size_sum
        self.zip_member_count = len(infos)

    def read(self, name):
        require(name in self.files, 'Required original file ' + name)
        return self.files[name]

    def parsed(self, name):
        return parse_json(self.read(name))

    def under(self, prefix):
        return {name[len(prefix):] for name in self.files if name.startswith(prefix)}


def validate_original(archive_bytes, cfg, expected_control_raw, expected_manifest_raw):
    CHECKS.clear()
    a = OriginalArchive(archive_bytes, cfg)
    root = cfg['original_prefix']
    frozen = root + '-prepare/frozen-payload/'
    packet = root + '-prepare/packet/'
    run = root + '-run/'
    preflight = root + '-preflight/'
    exact_pin(expected_control_raw, cfg['frozen_control'], 'Reviewed expected control identity')
    exact_pin(expected_manifest_raw, cfg['frozen_manifest'], 'Reviewed expected manifest identity')
    control_raw = a.read(packet + 'control.json')
    require(control_raw == expected_control_raw, 'Byte-exact original prepared control')
    control = parse_json(control_raw)
    manifest_raw = a.read(frozen + 'payload_manifest.json')
    require(manifest_raw == expected_manifest_raw, 'Byte-exact original frozen manifest')
    manifest = parse_json(manifest_raw)
    require(len(cfg['payload_inventory']) == 51 and len(manifest['files']) == 50,
            'Exact fifty-one frozen payload files')
    require(a.under(frozen) == set(cfg['payload_inventory']), 'Complete frozen payload membership')
    for path, expected in cfg['payload_inventory'].items():
        exact_pin(a.read(frozen + path), expected, 'Exact frozen payload ' + path)
    require(set(manifest['files']) == set(cfg['payload_inventory']) - {'payload_manifest.json'},
            'Frozen manifest inventories every non-self payload')
    for path, expected in manifest['files'].items():
        exact_pin(a.read(frozen + path), expected, 'Original manifest member ' + path)
    require(a.under(packet) == set(control['files']) | {'control.json'},
            'Complete original prepared packet membership')
    for path, expected in control['files'].items():
        exact_pin(a.read(packet + path), expected, 'Exact prepared member ' + path)
    require(a.parsed(frozen + 'input.json') == a.parsed(packet + 'provenance/input.json'),
            'Frozen input copied unchanged')
    preparation = a.parsed(root + '-prepare/preparation.json')
    require(preparation['status'] == 'EXACT_FIVE_TARGET_EIGHT_ENDPOINTS_PREPARED_NO_NATIVE'
            and preparation['source_commit'] == cfg['native_candidate']
            and preparation['workflow_run'] == str(cfg['native_run'])
            and preparation['control_sha256'] == cfg['frozen_control']['sha256']
            and preparation['payload_manifest_sha256'] == cfg['frozen_manifest']['sha256'],
            'Original preparation candidate and complete control pins')
    require(all(preparation[key] == 0 for key in
                ('native_processes', 'dependency_compilations', 'dependency_replays',
                 'provider_proof_archives_downloaded')), 'Preparation performs no proof or archive intake')
    serialized_control = (json.dumps(control, indent=2) + '\n').encode()
    run_control_raw = a.read(run + 'control.json')
    require(run_control_raw == serialized_control and a.parsed(run + 'control.json') == control,
            'Original run control has exact values and original ASCII serialization')
    require(a.read(preflight + 'control.json') == serialized_control,
            'Original preflight used the same exact control values')
    preflight_result = a.parsed(preflight + 'result.json')
    require(preflight_result['status'] == 'PREPARED_ONLY'
            and preflight_result['native_processes'] == 0
            and preflight_result['accepted_modules'] == [], 'Original preflight performs zero native stages')
    rows = control['modules']
    names = list(cfg['source_bodies'])
    require(len(rows) == 5 and [row['module'] for row in rows] == names,
            'Exact five original modules in frozen order')
    require([len(row['endpoints']) for row in rows] == [1, 1, 2, 2, 2]
            and cfg['expected_endpoint_counts'] == [1, 1, 2, 2, 2],
            'Exact full endpoint vector one-one-two-two-two')
    all_endpoints = [endpoint for row in rows for endpoint in row['endpoints']]
    require(len(all_endpoints) == len(set(all_endpoints)) == 8, 'Eight distinct complete endpoints')
    require(preparation['modules'] == names and preflight_result['modules'] == names
            and preflight_result['endpoints'] == all_endpoints, 'Preparation and preflight scopes exact')
    foundation = 'P196.Foundations.LychrelDigitSums'
    require(set(control['dependencies']) == {foundation}
            and control['dependency_compilations'] == control['dependency_replays'] == 0,
            'Only accepted Foundation copied; no old compilation or replay')
    dep = control['dependencies'][foundation]
    require(dep == {
        'source_sha256': 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57',
        'object_sha256': 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4',
        'trace_sha256': '9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea',
        'accepted_key': '24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7'},
        'Exact accepted Foundation source-object-trace-key identity')
    foundation_path = foundation.replace('.', '/')
    for extension, key in (('.lean', 'source_sha256'), ('.olean', 'object_sha256'), ('.trace', 'trace_sha256')):
        original = a.read(packet + 'work/' + foundation_path + extension)
        require(digest(original) == dep[key], 'Original accepted Foundation ' + extension)
        require(a.read(run + 'work/' + foundation_path + extension) == original
                and a.read(preflight + 'work/' + foundation_path + extension) == original,
                'Same copied Foundation bytes through preflight and native work ' + extension)
    copy = a.parsed(packet + 'provenance/FOUNDATION_COPY_RECEIPT.json')
    require(copy['status'] == 'EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE'
            and copy['native_processes'] == copy['dependency_compilations'] == copy['dependency_replays'] == 0
            and copy['provider_proof_archives_downloaded'] == 0,
            'Exact Foundation copy-only receipt and original intake counters')
    runtime = a.parsed(root + '-runtime-receipt.json')
    require(runtime['status'] == 'EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH'
            and runtime['artifact_id'] == cfg['runtime_artifact_id']
            and runtime['artifact_sha256'] == cfg['runtime_artifact_sha256'],
            'Exact accepted compiler-checker runtime hydration receipt')
    require(runtime['manifest_sha256'] == control['runtime']['manifest_sha256']
            and runtime['export_receipt_sha256'] == control['runtime']['export_receipt_sha256']
            and runtime['destination'] == '/workspace/scratch/ffba608bf883/native_runtime'
            and runtime['regular_files_verified'] == 4672, 'Complete accepted runtime manifest and path binding')
    require(all(runtime[key] == 0 for key in
                ('native_processes_launched', 'runtime_builds', 'p196_compilations',
                 'p196_replays', 'proof_acceptance_credit')), 'Runtime hydration executes no proofs')
    outcomes = a.parsed(root + '-job-outcomes.json')
    require(outcomes['source_commit'] == cfg['native_candidate']
            and outcomes['workflow_run'] == str(cfg['native_run'])
            and outcomes['workflow_attempt'] == '1'
            and outcomes['branch'] == cfg['native_branch']
            and outcomes['repository'] == cfg['repository'], 'Original workflow identity and attempt')
    require(outcomes['outcomes'] == {'PREPARE_OUTCOME': 'success', 'RUNTIME_OUTCOME': 'success',
                                    'NATIVE_OUTCOME': 'success'}
            and outcomes['canonical_acceptance_claimed'] is False
            and outcomes['publisher_executed'] is False
            and outcomes['native_processes_launched_by_this_recorder'] == 0,
            'Original successful workflow outcomes without publication or acceptance')
    result_raw = a.read(run + 'result.json')
    result = parse_json(result_raw)
    require(result['status'] == 'FIVE_MODULES_EIGHT_ENDPOINTS_PASS'
            and result['source_commit'] == cfg['native_candidate']
            and result['workflow_run'] == str(cfg['native_run']), 'Original successful terminal five-module result')
    require(result['native_processes'] == 15
            and result['dependency_compilations'] == result['dependency_replays'] == 0
            and len(result['accepted_modules']) == 5, 'Exactly fifteen original new stages and no old execution')
    require(result['endpoints'] == all_endpoints
            and result['endpoint_groups'] == dict(zip(cfg['expected_groups'],
                                                     [row['endpoints'] for row in rows])),
            'Complete original endpoint names and group map')
    available = {foundation}
    sources = {foundation: a.read(packet + 'work/' + foundation_path + '.lean')}
    validated, prior = [], []

    for index, row in enumerate(rows):
        name = row['module']
        short = name.split('.')[-1]
        module_path = name.replace('.', '/')
        base = run + 'modules/' + str(index).zfill(2) + '-' + short + '/'
        body = a.read(run + 'work/' + module_path + '.lean')
        obj = a.read(run + 'work/' + module_path + '.olean')
        audit = a.read(base + 'ImportedAudit.lean')
        require(body == cfg['source_bodies'][name].encode()
                and audit == cfg['audit_bodies'][name].encode(),
                'Exact frozen complete source and full audit bytes ' + short)
        exact_pin(body, {'bytes': row['source_bytes'], 'sha256': row['source_sha256']},
                  'Source control identity ' + short)
        exact_pin(audit, {'bytes': row['audit_bytes'], 'sha256': row['audit_sha256']},
                  'Audit control identity ' + short)
        require(body == a.read(packet + 'work/' + module_path + '.lean')
                and body == a.read(preflight + 'work/' + module_path + '.lean'),
                'Same original target source across all preparation stages ' + short)
        require(packet + 'work/' + module_path + '.olean' not in a.files
                and preflight + 'work/' + module_path + '.olean' not in a.files,
                'No new target object existed before the original native run ' + short)
        require(len(obj) > 0, 'Original target object exists ' + short)
        require(set(row['imports']) <= available, 'Exact ordered topological imports ' + short)
        validate_source(body, row['imports'])
        validate_source(audit, [name])
        require(row['source_origin'] == control['source_origins'][name]
                and row['original_source_commit'] is None,
                'Actual source packet and independent review authority ' + short)
        require(row['audit_layout'] == 'batched'
                and len(row['type_examples']) == len(row['audit_print_names']) ==
                cfg['expected_endpoint_counts'][index], 'Complete full-type count ' + short)
        for printed, endpoint in zip(row['audit_print_names'], row['endpoints']):
            require(printed == endpoint or
                    (endpoint == 'P196.Direct196Nongrowth.' + printed
                     and '\nopen P196.Direct196Nongrowth\n' in row['audit_header']),
                    'Exact printed endpoint spelling ' + endpoint)
        literal_audit = row['audit_header'] + '\n'.join(row['type_examples']) + '\n' + ''.join(
            '#print axioms ' + endpoint + '\n' for endpoint in row['audit_print_names'])
        require(audit == literal_audit.encode() and audit == a.read(packet + row['audit_path']),
                'Complete literal endpoint type and axiom audit renderer ' + short)
        require(sum(line == 'example' or line.startswith('example ') or line.startswith('example:')
                    for line in strip(audit.decode()).splitlines()) == cfg['expected_endpoint_counts'][index],
                'All explicit intended-type examples ' + short)
        require(a.parsed(base + 'evidence/control.json') == row,
                'Whole original per-module control ' + short)
        reuse_raw = a.read(base + 'evidence/dependency-reuse.json')
        require(parse_json(reuse_raw) == {'original_dependencies': control['dependencies'],
                'accepted_prior_targets': prior, 'dependency_compilations': 0, 'dependency_replays': 0},
                'Exact original prior-prefix object reuse and zero old native ' + short)
        sources[name] = body
        available.add(name)
        records = []
        stage_pins = {}
        work = cfg['original_work']
        source_path = work + '/' + module_path + '.lean'
        object_path = work + '/' + module_path + '.olean'
        audit_path = '/home/runner/work/_temp/' + base + 'ImportedAudit.lean'
        commands = {
            'compile': [cfg['compiler'], '-DwarningAsError=true', '-j1', '-o', object_path, source_path],
            'replay': [cfg['checker'], '-v', name],
            'audit': [cfg['compiler'], '-DwarningAsError=true', '-j1', audit_path]}
        for stage in ('compile', 'replay', 'audit'):
            receipt_path = base + 'evidence/' + stage + '.json'
            log_path = base + 'evidence/' + stage + '.log'
            record_raw = a.read(receipt_path)
            log = a.read(log_path)
            record = parse_json(record_raw)
            require(record['stage'] == stage and record['status'] == 'PASS' and record['exit_code'] == 0,
                    'Original successful stage ' + short + ' ' + stage)
            require(record['command'] == commands[stage] and record['cwd'] == work
                    and record['LEAN_PATH'] == work and record['LEAN_NUM_THREADS'] == '1'
                    and record['limits'] == cfg['limits'],
                    'Exact original compiler-checker command and limits ' + short + ' ' + stage)
            require(record['source_sha256'] == digest(body)
                    and record['audit_source_sha256'] == digest(audit)
                    and record['object_sha256'] == digest(obj)
                    and record['object_bytes'] == len(obj),
                    'Original same source-audit-object binding ' + short + ' ' + stage)
            require(record['log_sha256'] == digest(log)
                    and record['dependency_reuse_sha256'] == digest(reuse_raw),
                    'Original raw stage-log and prior-prefix binding ' + short + ' ' + stage)
            require(type(record['seconds']) in (int, float) and math.isfinite(record['seconds'])
                    and 0 <= record['seconds'] <= 1205, 'Bounded original duration ' + short + ' ' + stage)
            require(('input_object_sha256' not in record) if stage == 'compile'
                    else record['input_object_sha256'] == digest(obj),
                    'New compile or exact unchanged input object ' + short + ' ' + stage)
            require(not any(key in record for key in ('binding_error', 'launch_error')),
                    'No concealed original binding or launch error ' + short + ' ' + stage)
            records.append(record)
            stage_pins[stage] = {'receipt_path': receipt_path, 'receipt': pin(record_raw),
                                 'log_path': log_path, 'log': pin(log)}
        module_raw = a.read(base + 'result.json')
        module_result = parse_json(module_raw)
        selected = result['accepted_modules'][index]
        require(selected == {**module_result,
                'result_sha256': digest(module_raw),
                'result_path': 'modules/' + str(index).zfill(2) + '-' + short + '/result.json'},
                'Exact selected original module result ' + short)
        require(module_result['status'] == 'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS'
                and module_result['module'] == name and module_result['records'] == records,
                'Complete original compile-replay-full-audit stages ' + short)
        expected_fields = {
            'source_sha256': digest(body), 'object_sha256': digest(obj), 'object_bytes': len(obj),
            'audit_sha256': digest(audit), 'control_sha256': digest(control_raw),
            'driver_sha256': digest(a.read(packet + 'mirrored_generic_five_gate.py')),
            'source_commit': cfg['native_candidate'], 'workflow_run': str(cfg['native_run']),
            'native_processes': 3, 'full_type_examples': cfg['expected_endpoint_counts'][index],
            'dependency_compilations': 0, 'dependency_replays': 0,
            'endpoints': row['endpoints'], 'explicit_type_examples': row['type_examples'],
            'original_source_commit': None,
            'original_source_packet_blob': row['source_origin']['packet_blob'],
            'independent_source_review_blob': row['source_origin']['review_blob'],
            'scope': cfg['expected_scopes'][index], 'mathematical_group': cfg['expected_groups'][index]}
        for key, value in expected_fields.items():
            require(module_result[key] == value, 'Original module field ' + short + ' ' + key)
        axioms = parse_axioms(a.read(base + 'evidence/audit.log').decode(), row['endpoints'])
        require(axioms == module_result['axioms'], 'Every original endpoint axiom set ' + short)
        validated.append({
            'status': 'ORIGINAL_FULLY_VALIDATED_ROOT_ACCEPTANCE_PENDING',
            'group': module_result['mathematical_group'], 'module': name,
            'original_index': index, 'source_candidate': cfg['native_candidate'],
            'run': cfg['native_run'], 'attempt': 1, 'job': cfg['native_job'],
            'source': pin(body), 'object': pin(obj), 'audit': pin(audit), 'result': pin(module_raw),
            'original_source_path': run + 'work/' + module_path + '.lean',
            'original_object_path': run + 'work/' + module_path + '.olean',
            'original_audit_path': base + 'ImportedAudit.lean',
            'original_result_path': base + 'result.json',
            'full_types': row['type_examples'], 'endpoints': row['endpoints'],
            'records': records, 'stage_pins': stage_pins, 'axioms': axioms,
            'imports': row['imports'], 'original_dependency_reuse': pin(reuse_raw),
            'prior_accepted_original_targets': list(prior), 'native_reruns': 0})
        prior.append({'module': name, 'source_sha256': digest(body),
                      'object_sha256': digest(obj), 'result_sha256': digest(module_raw)})
    require(len(available) == 6, 'Exact one-old five-new import closure')
    todo, closure = names[:], set()
    while todo:
        name = todo.pop()
        if name in closure:
            continue
        require(name in sources, 'Complete original import source ' + name)
        closure.add(name)
        todo.extend(item for item in imports(sources[name].decode()) if item.startswith('P196.'))
    require(closure == available == set(sources), 'Exact reachable original project import graph')
    run_work = a.under(run + 'work/')
    require({name[:-6].replace('/', '.') for name in run_work if name.endswith('.olean')} == available,
            'Exactly the six expected objects in original native work')
    require({name[:-5].replace('/', '.') for name in run_work if name.endswith('.lean')} == available,
            'Exactly the six expected sources in original native work')
    progress = a.parsed(run + 'progress.json')
    require(progress['status'] == 'ALL_MODULES_ACCEPTED'
            and progress['accepted_modules'] == result['accepted_modules']
            and progress['native_processes'] == 15 and progress['next_module'] is None,
            'Original terminal progress matches all five module records')
    require(sum(len(item['records']) for item in validated) == 15
            and sum(len(item['endpoints']) for item in validated) == 8,
            'All fifteen original stages and eight full endpoints validated')
    report = {
        'schema': 'p196-r91-original-generic-five-data-custody-v1',
        'status': 'PASS_EXACT_ORIGINAL_FIVE_MODULES_EIGHT_ENDPOINTS_DATA_BINDINGS',
        'canonical_acceptance_claimed': False, 'root_acceptance_pending': True,
        'native_candidate': cfg['native_candidate'], 'original_run': cfg['native_run'],
        'original_attempt': 1, 'original_job': cfg['native_job'],
        'artifact_id': cfg['original_artifact']['id'], 'archive': pin(archive_bytes),
        'all_zip_members_crc_verified': True, 'zip_members': a.zip_member_count,
        'regular_original_files': len(a.files), 'uncompressed_bytes': a.total_expanded_bytes,
        'check_count': len(CHECKS), 'checks': list(CHECKS), 'validated_original_modules': validated,
        'prepared_control': pin(control_raw), 'run_control': pin(run_control_raw),
        'frozen_manifest': pin(manifest_raw), 'original_terminal_result': pin(result_raw),
        'runtime_receipt': runtime, 'original_workflow_outcomes': outcomes,
        'full_endpoint_vector': [1, 1, 2, 2, 2], 'original_native_stages': 15,
        'original_dependency_compilations': 0, 'original_dependency_replays': 0,
        'collector_native_processes': 0, 'proof_reruns': 0, 'original_log_acquisitions': 0,
        'original_archive_acquisitions': 1, 'acceptance_registry_writes': 0,
        'limitations': [
            'This verifies the preserved original native receipts as data; it does not execute Lean or a checker.',
            'Root alone reviews this custody report and publishes mathematical acceptance.',
            'The conditional theorem results do not establish an actual196 occurrence or solve P196.']}
    return report, a

# Hosted custody transport. Only fixed GitHub data endpoints are used.
import argparse
import base64
import datetime
import os
import pathlib
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

class StopWithoutRetry(RuntimeError):
    pass

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + '\n').encode()

def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def write_state(output, state):
    temporary = output / 'REQUEST_STATE.tmp'
    temporary.write_bytes(json_bytes(state))
    temporary.replace(output / 'REQUEST_STATE.json')

class GithubCustody:
    def __init__(self, cfg, token, output, state):
        self.cfg, self.token, self.output, self.state = cfg, token, output, state
        self.api_root = 'https://api.github.com'
        self.repo_path = '/repos/' + cfg['repository']
        self.opener = urllib.request.build_opener(NoRedirect())
        self.post_labels = set()
        self.created_blobs = {}
        self.tree_cache = {}
        self.repository_id = None
        self.last_post_started = 0.0

    def fail(self, operation, code=None):
        self.state['status'] = 'STOPPED_NO_AUTOMATIC_RETRY'
        self.state['failed_operation'] = operation
        if code is not None:
            self.state['http_status'] = code
        write_state(self.output, self.state)
        raise StopWithoutRetry(operation)

    def api(self, method, path, label, payload=None, expected_status=200):
        allowed_get = (
            self.repo_path,
            self.repo_path + '/actions/runs/' + str(self.cfg['native_run']),
            self.repo_path + '/actions/jobs/' + str(self.cfg['native_job']),
            self.repo_path + '/actions/artifacts/' + str(self.cfg['original_artifact']['id']))
        prefix_get = tuple(self.repo_path + suffix for suffix in
                           ('/git/commits/', '/git/trees/', '/git/blobs/', '/git/ref/heads/'))
        allowed_post = {self.repo_path + suffix for suffix in
                        ('/git/blobs', '/git/trees', '/git/commits')} | {'/graphql'}
        if method == 'GET':
            require(path in allowed_get or path.startswith(prefix_get), 'Fixed read-only GitHub endpoint')
            require(payload is None, 'No request body on metadata read')
        elif method == 'POST':
            require(path in allowed_post and label not in self.post_labels, 'Single fixed Git data mutation')
            self.post_labels.add(label)
            wait_seconds = max(0.0, 1.25 - (time.monotonic() - self.last_post_started))
            if wait_seconds:
                time.sleep(wait_seconds)  # Throttle distinct writes, never retry one.
            self.last_post_started = time.monotonic()
            self.state['mutation_attempts'].append({'operation': label, 'path': path})
            write_state(self.output, self.state)
        else:
            raise ValueError('Forbidden HTTP method')
        request = urllib.request.Request(self.api_root + path,
            data=json_bytes(payload) if payload is not None else None, method=method,
            headers={'Authorization': 'Bearer ' + self.token,
                     'Accept': 'application/vnd.github+json',
                     'X-GitHub-Api-Version': '2022-11-28',
                     'Content-Type': 'application/json', 'User-Agent': 'Serotine91-Exact-Data-Custody'})
        try:
            with self.opener.open(request, timeout=120) as response:
                if response.status != expected_status:
                    self.fail(label, response.status)
                raw = response.read(160 * 1024 * 1024 + 1)
                if len(raw) > 160 * 1024 * 1024:
                    self.fail(label + '-oversized-response')
                value = parse_json(raw)
        except StopWithoutRetry:
            raise
        except urllib.error.HTTPError as error:
            self.fail(label, error.code)
        except Exception:
            self.fail(label + '-response-uncertain')
        self.state['completed_api_operations'].append(label)
        write_state(self.output, self.state)
        return value

    def ref_head(self, label):
        branch = self.cfg['collector_branch']
        encoded = urllib.parse.quote(branch, safe='/')
        value = self.api('GET', self.repo_path + '/git/ref/heads/' + encoded, label)
        require(value['ref'] == 'refs/heads/' + branch and value['object']['type'] == 'commit',
                'Exact owned branch reference')
        return value['object']['sha']

    def get_commit(self, oid, label):
        require(re.fullmatch(r'[0-9a-f]{40}', oid) is not None, 'Exact commit OID syntax')
        value = self.api('GET', self.repo_path + '/git/commits/' + oid, label)
        require(value['sha'] == oid, 'Exact commit object response')
        return value

    def get_tree(self, oid):
        if oid not in self.tree_cache:
            value = self.api('GET', self.repo_path + '/git/trees/' + oid, 'read-tree-' + oid)
            require(value['sha'] == oid and value.get('truncated') is False,
                    'Complete immediate Git tree response')
            entries = {}
            for row in value['tree']:
                require('/' not in row['path'] and row['path'] not in entries,
                        'Distinct immediate Git tree names')
                entries[row['path']] = {'mode': row['mode'], 'type': row['type'], 'sha': row['sha']}
            require(tree_oid(entries) == oid, 'Independent binary Git tree identity')
            self.tree_cache[oid] = entries
        return self.tree_cache[oid]

    def path_tree(self, root_oid, components):
        current = root_oid
        for name in components:
            rows = self.get_tree(current)
            if name not in rows:
                return None
            require(rows[name]['type'] == 'tree' and rows[name]['mode'] == '040000',
                    'Custody prefix traverses only Git directories')
            current = rows[name]['sha']
        return current

    def put_blob(self, raw, label):
        identity = pin(raw)
        oid = identity['git_blob']
        if oid in self.created_blobs:
            require(self.created_blobs[oid] == identity, 'Repeated content-addressed identity agrees')
            return oid
        value = self.api('POST', self.repo_path + '/git/blobs', 'create-blob-' + oid,
                         {'content': base64.b64encode(raw).decode('ascii'), 'encoding': 'base64'}, 201)
        require(value['sha'] == oid, 'Created original Git blob identity ' + label)
        readback = self.api('GET', self.repo_path + '/git/blobs/' + oid, 'readback-blob-' + oid)
        require(readback['sha'] == oid and readback['size'] == len(raw)
                and readback['encoding'] == 'base64', 'Original Git blob readback envelope ' + label)
        encoded = ''.join(readback['content'].split())
        restored = base64.b64decode(encoded, validate=True)
        require(restored == raw, 'Complete original Git blob byte readback ' + label)
        self.created_blobs[oid] = identity
        self.state['blobs_readback_exact'][oid] = identity
        write_state(self.output, self.state)
        return oid

    def cas(self, expected, after, label):
        require(self.ref_head(label + '-fresh-head') == expected, 'Fresh exact owned-branch CAS head')
        commit = self.get_commit(after, label + '-new-commit')
        require([parent['sha'] for parent in commit['parents']] == [expected],
                'CAS commit is exactly one child of the expected head')
        client_id = 'serotine91-custody-' + str(self.cfg['native_run']) + '-' + label
        query = ('mutation($input: UpdateRefsInput!) { updateRefs(input: $input) { clientMutationId } }')
        variables = {'input': {'repositoryId': self.repository_id,
            'clientMutationId': client_id,
            'refUpdates': [{'name': 'refs/heads/' + self.cfg['collector_branch'],
                           'beforeOid': expected, 'afterOid': after, 'force': False}]}}
        value = self.api('POST', '/graphql', label,
                         {'query': query, 'variables': variables})
        if value.get('errors') or value.get('data', {}).get('updateRefs', {}).get('clientMutationId') != client_id:
            self.fail(label + '-mutation-result-uncertain')
        if self.ref_head(label + '-exact-readback') != after:
            self.fail(label + '-ref-readback-uncertain')
        self.state['confirmed_branch_head'] = after
        self.state['confirmed_ref_mutations'].append(
            {'branch': self.cfg['collector_branch'], 'before': expected, 'after': after,
             'force': False, 'atomic_before_oid_guard': True})
        write_state(self.output, self.state)

def tree_oid(entries):
    body = bytearray()
    for name, item in sorted(entries.items(),
                             key=lambda pair: (pair[0] + ('/' if pair[1]['type'] == 'tree' else '')).encode()):
        mode = '40000' if item['type'] == 'tree' else item['mode']
        body.extend((mode + ' ' + name).encode() + b'\0' + bytes.fromhex(item['sha']))
    return hashlib.sha1(b'tree ' + str(len(body)).encode() + b'\0' + body).hexdigest()

def flat_tree_oid(files):
    node = {}
    for path, oid in files.items():
        parts = path.split('/')
        current = node
        for name in parts[:-1]:
            require(not isinstance(current.get(name), str), 'No publication path prefix collision')
            current = current.setdefault(name, {})
        require(parts[-1] not in current, 'No publication path collision')
        current[parts[-1]] = oid
    def finish(current):
        entries = {}
        for name, value in current.items():
            entries[name] = ({'mode': '040000', 'type': 'tree', 'sha': finish(value)}
                             if isinstance(value, dict)
                             else {'mode': '100644', 'type': 'blob', 'sha': value})
        return tree_oid(entries)
    return finish(node)

def replaced_root_oid(api, root_oid, prefix, new_subtree):
    components = prefix.split('/')
    def replace(current_oid, index):
        entries = dict(api.get_tree(current_oid)) if current_oid else {}
        name = components[index]
        if index + 1 == len(components):
            child = new_subtree
        else:
            old = entries.get(name)
            require(old is None or old['type'] == 'tree', 'Preserve all existing non-custody paths')
            child = replace(None if old is None else old['sha'], index + 1)
        entries[name] = {'mode': '040000', 'type': 'tree', 'sha': child}
        return tree_oid(entries)
    return replace(root_oid, 0)

def publish_exact(api, expected, files, label):
    require(all(path and not path.startswith('/') and
                all(part not in ('', '.', '..', '.git') for part in path.split('/'))
                for path in files), 'Safe exact publication file paths')
    base = api.get_commit(expected, label + '-base-commit')
    base_tree = base['tree']['sha']
    prefix = api.cfg['custody_prefix']
    subtree = flat_tree_oid(files)
    root_oid = replaced_root_oid(api, base_tree, prefix, subtree)
    elements = [{'path': prefix + '/' + path, 'mode': '100644', 'type': 'blob', 'sha': oid}
                for path, oid in sorted(files.items())]
    value = api.api('POST', api.repo_path + '/git/trees', label + '-create-tree',
                    {'base_tree': base_tree, 'tree': elements}, 201)
    require(value['sha'] == root_oid, 'Exact whole tree; all unrelated paths remain identical')
    commit = api.api('POST', api.repo_path + '/git/commits', label + '-create-commit',
                     {'message': 'Preserve original five-module data custody: ' + label,
                      'tree': root_oid, 'parents': [expected]}, 201)
    oid = commit['sha']
    require(commit['tree']['sha'] == root_oid
            and [row['sha'] for row in commit['parents']] == [expected],
            'Exact custody commit tree and sole parent')
    api.cas(expected, oid, label + '-cas')
    return {'commit': oid, 'root_tree': root_oid, 'custody_subtree': subtree,
            'parent': expected, 'branch': api.cfg['collector_branch'],
            'files': len(files), 'prefix': prefix}

def original_metadata(api):
    cfg = api.cfg
    repository = api.api('GET', api.repo_path, 'original-repository-metadata')
    require(repository['full_name'] == cfg['repository']
            and isinstance(repository['node_id'], str), 'Exact GitHub repository identity')
    api.repository_id = repository['node_id']
    run = api.api('GET', api.repo_path + '/actions/runs/' + str(cfg['native_run']),
                  'original-run-metadata')
    require(run['id'] == cfg['native_run'] and run['run_attempt'] == 1
            and run['head_sha'] == cfg['native_candidate']
            and run['head_branch'] == cfg['native_branch']
            and run['status'] == 'completed' and run['conclusion'] == 'success',
            'Exact original completed native workflow run')
    job = api.api('GET', api.repo_path + '/actions/jobs/' + str(cfg['native_job']),
                  'original-job-metadata')
    require(job['id'] == cfg['native_job'] and job['run_id'] == cfg['native_run']
            and job['run_attempt'] == 1 and job['head_sha'] == cfg['native_candidate']
            and job['status'] == 'completed' and job['conclusion'] == 'success',
            'Exact original completed native job')
    native_name = 'Compile five targets in order replay each same object and audit all eight complete types'
    require(any(step['name'] == native_name and step['status'] == 'completed'
                and step['conclusion'] == 'success' for step in job['steps']),
            'Original native step completed successfully')
    require(all(step['status'] == 'completed' and step['conclusion'] == 'success'
                for step in job['steps']), 'Every original hosted step completed successfully')
    artifact = api.api('GET', api.repo_path + '/actions/artifacts/' +
                       str(cfg['original_artifact']['id']), 'original-artifact-metadata')
    expected = cfg['original_artifact']
    require(artifact['id'] == expected['id'] and artifact['name'] == expected['name']
            and artifact['size_in_bytes'] == expected['bytes']
            and artifact['digest'] == 'sha256:' + expected['sha256']
            and artifact['expired'] is False,
            'Exact unexpired original artifact identity and server digest')
    require(artifact['workflow_run']['id'] == cfg['native_run']
            and artifact['workflow_run']['head_sha'] == cfg['native_candidate'],
            'Original archive belongs to the exact completed native run')
    # Store only response data relevant to the original receipt, not credentials.
    return {
        'repository': {'full_name': repository['full_name'], 'node_id': repository['node_id']},
        'run': {key: run[key] for key in
                ('id', 'run_attempt', 'head_sha', 'head_branch', 'status', 'conclusion', 'workflow_id')},
        'job': {key: job[key] for key in
                ('id', 'run_id', 'run_attempt', 'head_sha', 'status', 'conclusion', 'steps')},
        'artifact': {key: artifact[key] for key in
                     ('id', 'name', 'size_in_bytes', 'digest', 'expired', 'workflow_run')},
        'metadata_reads_only': True, 'original_log_requests': 0}

def acquire_once(api):
    state, cfg = api.state, api.cfg
    require(state.get('claim_commit') == state.get('confirmed_branch_head'),
            'Exact durable acquisition claim confirmed before original request')
    require(state['artifact_redirect_request_attempts'] == state['original_archive_request_attempts'] == 0,
            'Original archive has never been requested by this collector')
    state['artifact_redirect_request_attempts'] = 1
    state['status'] = 'ORIGINAL_ARTIFACT_REDIRECT_REQUEST_STARTED_NO_RETRY'
    write_state(api.output, state)
    path = api.repo_path + '/actions/artifacts/' + str(cfg['original_artifact']['id']) + '/zip'
    request = urllib.request.Request(api.api_root + path, method='GET',
        headers={'Authorization': 'Bearer ' + api.token,
                 'Accept': 'application/vnd.github+json',
                 'X-GitHub-Api-Version': '2022-11-28',
                 'User-Agent': 'Serotine91-Exact-Data-Custody'})
    response = None
    try:
        try:
            response = api.opener.open(request, timeout=120)
        except urllib.error.HTTPError as error:
            if error.code == 302:
                response = error
            else:
                api.fail('original-redirect-failed-no-retry', error.code)
        if response.status != 302:
            api.fail('original-redirect-unexpected-status', response.status)
        location = response.headers.get('Location')
        response.close()
    except StopWithoutRetry:
        raise
    except Exception:
        api.fail('original-redirect-outcome-uncertain-no-retry')
    parsed = urllib.parse.urlsplit(location or '')
    host = (parsed.hostname or '').lower()
    require(parsed.scheme == 'https' and parsed.username is None and parsed.password is None
            and parsed.port in (None, 443)
            and (host.endswith('.blob.core.windows.net')
                 or host.endswith('.githubusercontent.com')
                 or host.endswith('.amazonaws.com')),
            'Trusted HTTPS artifact redirect; no credential forwarding')
    state['original_archive_request_attempts'] = 1
    state['artifact_redirect_host'] = host
    state['status'] = 'ORIGINAL_ARCHIVE_REQUEST_STARTED_NO_RETRY'
    write_state(api.output, state)
    archive_path = api.output / cfg['original_archive_filename']
    request = urllib.request.Request(location, method='GET',
        headers={'Accept': 'application/octet-stream', 'User-Agent': 'Serotine91-Exact-Data-Custody'})
    total = 0
    try:
        with archive_path.open('xb') as handle:
            with api.opener.open(request, timeout=120) as stream:
                if stream.status != 200:
                    api.fail('original-archive-unexpected-status', stream.status)
                declared = stream.headers.get('Content-Length')
                if declared is not None:
                    require(declared.isdigit() and int(declared) == cfg['original_artifact']['bytes'],
                            'Original archive HTTP length')
                while True:
                    chunk = stream.read(1024 * 1024)
                    if not chunk:
                        break
                    total += len(chunk)
                    require(total <= cfg['original_artifact']['bytes'], 'Original archive bounded download')
                    handle.write(chunk)
        raw = archive_path.read_bytes()
        exact_pin(raw, {key: cfg['original_artifact'][key] for key in ('bytes', 'sha256')},
                  'Original downloaded ZIP byte length and SHA256')
    except StopWithoutRetry:
        raise
    except Exception:
        state['partial_original_bytes_written'] = archive_path.stat().st_size if archive_path.exists() else 0
        api.fail('original-archive-incomplete-or-invalid-no-retry')
    state['original_archives_fully_acquired'] = 1
    state['archive'] = pin(raw)
    state['status'] = 'ORIGINAL_ARCHIVE_ACQUIRED_EXACTLY_ONCE'
    write_state(api.output, state)
    return raw


def validate_frozen_expectations(cfg, bodies):
    control_raw = bodies['EXPECTED_CONTROL.json']
    manifest_raw = bodies['EXPECTED_PAYLOAD_MANIFEST.json']
    exact_pin(control_raw, cfg['frozen_control'], 'Pre-acquisition frozen control')
    exact_pin(manifest_raw, cfg['frozen_manifest'], 'Pre-acquisition frozen manifest')
    control = parse_json(control_raw)
    manifest = parse_json(manifest_raw)
    require(flat_tree_oid({path: item['git_blob'] for path, item in
                           cfg['payload_inventory'].items()}) == cfg['frozen_payload_tree'],
            'Pure Git-tree algorithm reproduces known fifty-one-file native payload')
    require(len(control['modules']) == 5
            and [len(row['endpoints']) for row in control['modules']] == [1, 1, 2, 2, 2],
            'Pre-acquisition exact full endpoint vector')
    require(set(manifest['files']) == set(cfg['payload_inventory']) - {'payload_manifest.json'},
            'Pre-acquisition full frozen member set')
    available = {'P196.Foundations.LychrelDigitSums'}
    for row in control['modules']:
        name, short = row['module'], row['module'].split('.')[-1]
        source = cfg['source_bodies'][name].encode()
        audit = cfg['audit_bodies'][name].encode()
        exact_pin(source, cfg['payload_inventory']['sources/' + short + '.lean.txt'],
                  'Pre-acquisition exact reviewed source ' + short)
        exact_pin(audit, cfg['payload_inventory']['audits/' + short + '.lean.txt'],
                  'Pre-acquisition exact reviewed audit ' + short)
        require(len(source) == row['source_bytes'] and digest(source) == row['source_sha256']
                and len(audit) == row['audit_bytes'] and digest(audit) == row['audit_sha256'],
                'Pre-acquisition source and audit control bindings ' + short)
        expected = row['audit_header'] + '\n'.join(row['type_examples']) + '\n' + ''.join(
            '#print axioms ' + endpoint + '\n' for endpoint in row['audit_print_names'])
        require(audit == expected.encode(), 'Pre-acquisition complete literal audit ' + short)
        validate_source(source, row['imports'])
        validate_source(audit, [name])
        require(set(row['imports']) <= available, 'Pre-acquisition exact topological import ' + short)
        available.add(name)
    require(len(available) == 6, 'Pre-acquisition exact original module closure')

def boot_files(args):
    base = pathlib.Path(__file__).resolve().parent
    ready_raw = (base / 'READY.json').read_bytes()
    require(digest(ready_raw) == args.expected_ready, 'Root-reviewed exact READY manifest')
    ready = parse_json(ready_raw)
    required = {'collect_original.py', 'EXPECTED_CONTROL.json',
                'EXPECTED_PAYLOAD_MANIFEST.json', 'EXPECTATIONS.json'}
    require(set(ready['files']) == required, 'Exact collector program and data inventory')
    bodies = {}
    for name, expected in ready['files'].items():
        path = base / name
        require(path.is_file() and not path.is_symlink(), 'Regular reviewed collector input ' + name)
        bodies[name] = path.read_bytes()
        exact_pin(bodies[name], expected, 'Exact reviewed collector input ' + name)
    require(pathlib.Path(__file__).name == 'collect_original.py', 'Only the reviewed standalone collector')
    cfg = parse_json(bodies['EXPECTATIONS.json'])
    validate_frozen_expectations(cfg, bodies)
    require(os.environ.get('GITHUB_ACTIONS') == 'true'
            and os.environ.get('GITHUB_EVENT_NAME') == 'push'
            and os.environ.get('GITHUB_REPOSITORY') == cfg['repository']
            and os.environ.get('GITHUB_REF') == 'refs/heads/' + cfg['collector_branch']
            and os.environ.get('GITHUB_REF_NAME') == cfg['collector_branch']
            and os.environ.get('GITHUB_RUN_ATTEMPT') == '1',
            'First attempt on the one exact isolated collector branch')
    expected_workflow_ref = (cfg['repository'] + '/' + cfg['workflow_path'] +
                             '@refs/heads/' + cfg['collector_branch'])
    require(os.environ.get('GITHUB_WORKFLOW_REF') == expected_workflow_ref,
            'Exact dedicated collector workflow')
    candidate = os.environ.get('GITHUB_SHA', '')
    require(re.fullmatch(r'[0-9a-f]{40}', candidate) is not None
            and candidate != cfg['native_candidate'], 'Distinct reviewed collector commit identity')
    event = parse_json(pathlib.Path(os.environ['GITHUB_EVENT_PATH']).read_bytes())
    require(event['after'] == candidate and event['ref'] == 'refs/heads/' + cfg['collector_branch']
            and event['repository']['full_name'] == cfg['repository']
            and event.get('deleted') is False, 'Exact original collector push event')
    require(os.environ.get('GITHUB_RUN_ID', '').isdigit()
            and os.environ['GITHUB_RUN_ID'] != str(cfg['native_run']),
            'Separate collector run; original run is never repeated')
    output = pathlib.Path(args.output).absolute()
    runner_temp = pathlib.Path(os.environ['RUNNER_TEMP']).resolve()
    require(output.parent.resolve() == runner_temp and not output.exists(),
            'Fresh collector output directly inside hosted runner temporary storage')
    output.mkdir(mode=0o700)
    token = os.environ.get('GH_TOKEN')
    require(isinstance(token, str) and len(token) > 0, 'Assigned ephemeral workflow token exists')
    state = {
        'schema': 'p196-r91-exact-original-custody-attempt-state-v1',
        'status': 'BOOT_VERIFIED_NO_PROVIDER_ARCHIVE_REQUEST',
        'collector_candidate': candidate, 'collector_run': int(os.environ['GITHUB_RUN_ID']),
        'collector_attempt': 1, 'collector_branch': cfg['collector_branch'],
        'original_run': cfg['native_run'], 'original_artifact_id': cfg['original_artifact']['id'],
        'artifact_redirect_request_attempts': 0, 'original_archive_request_attempts': 0,
        'original_archives_fully_acquired': 0, 'original_log_requests': 0,
        'native_processes': 0, 'acceptance_registry_writes': 0,
        'mutation_attempts': [], 'completed_api_operations': [], 'confirmed_ref_mutations': [],
        'blobs_readback_exact': {}, 'started_utc': utc_now(),
        'retry_authorized': False}
    write_state(output, state)
    bodies['READY.json'] = ready_raw
    return cfg, bodies, ready, output, token, state

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--expected-ready', required=True)
    parser.add_argument('--output', required=True)
    args = parser.parse_args()
    cfg, bodies, ready, output, token, state = boot_files(args)
    api = GithubCustody(cfg, token, output, state)
    try:
        metadata = original_metadata(api)
        metadata_raw = json_bytes(metadata)
        (output / 'ORIGINAL_METADATA.json').write_bytes(metadata_raw)
        candidate = state['collector_candidate']
        require(api.ref_head('collector-initial-head') == candidate,
                'Owned collector branch still equals this reviewed push')
        candidate_commit = api.get_commit(candidate, 'collector-source-commit')
        require([parent['sha'] for parent in candidate_commit['parents']] == [cfg['native_candidate']],
                'Collector has exactly the completed native candidate as its sole parent')
        require(api.path_tree(candidate_commit['tree']['sha'], cfg['custody_prefix'].split('/')) is None,
                'No earlier acquisition claim or custody exists for this artifact')
        claim = {
            'schema': 'p196-r91-one-original-artifact-acquisition-claim-v1',
            'status': 'DURABLE_ONE_SHOT_CLAIM_BEFORE_ANY_ORIGINAL_ARTIFACT_REQUEST',
            'collector_candidate': candidate, 'collector_run': state['collector_run'],
            'collector_attempt': 1, 'collector_branch': cfg['collector_branch'],
            'native_candidate': cfg['native_candidate'], 'native_run': cfg['native_run'],
            'native_attempt': 1, 'native_job': cfg['native_job'],
            'artifact': cfg['original_artifact'], 'reviewed_ready_sha256': args.expected_ready,
            'acquisition_budget_consumed': True, 'actual_acquisitions_at_claim_time': 0,
            'automatic_retry_authorized': False, 'original_logs_requested': 0,
            'native_processes': 0, 'canonical_acceptance_claimed': False,
            'meaning': 'If later transport or publication is uncertain, stop. Root must inspect this claim and available custody; do not reacquire the original archive.',
            'created_utc': utc_now()}
        claim_raw = json_bytes(claim)
        (output / 'ACQUISITION_CLAIM.json').write_bytes(claim_raw)
        claim_blob = api.put_blob(claim_raw, 'durable-acquisition-claim')
        claim_binding = publish_exact(api, candidate, {'ACQUISITION_CLAIM.json': claim_blob}, 'claim')
        state['claim_commit'] = claim_binding['commit']
        state['status'] = 'DURABLE_ONE_SHOT_CLAIM_CONFIRMED'
        write_state(output, state)
        archive_bytes = acquire_once(api)
        validation_ok = False
        original = None
        try:
            report, original = validate_original(
                archive_bytes, cfg, bodies['EXPECTED_CONTROL.json'],
                bodies['EXPECTED_PAYLOAD_MANIFEST.json'])
            validation_ok = True
        except Exception as error:
            report = {
                'schema': 'p196-r91-original-generic-five-data-custody-v1',
                'status': 'ORIGINAL_DATA_VALIDATION_FAILED_PRESERVED_WITHOUT_ACCEPTANCE',
                'canonical_acceptance_claimed': False, 'root_acceptance_pending': True,
                'native_candidate': cfg['native_candidate'], 'original_run': cfg['native_run'],
                'original_job': cfg['native_job'], 'artifact_id': cfg['original_artifact']['id'],
                'archive': pin(archive_bytes), 'failure_class': type(error).__name__,
                'failure_label': str(error)[:1200] if isinstance(error, ValueError) else None,
                'completed_check_count': len(CHECKS), 'completed_checks': list(CHECKS),
                'original_archive_acquisitions': 1, 'original_log_acquisitions': 0,
                'collector_native_processes': 0, 'native_reruns': 0,
                'validated_original_modules': [],
                'limitations': ['The complete unchanged ZIP is preserved. No source or receipt is repaired and no acceptance is published.']}
        report['claim_commit'] = claim_binding['commit']
        report['collector_candidate'] = candidate
        report['collector_run'] = state['collector_run']
        report['collector_program'] = pin(bodies['collect_original.py'])
        report['collector_expectations'] = pin(bodies['EXPECTATIONS.json'])
        report_raw = json_bytes(report)
        (output / 'VALIDATION_REPORT.json').write_bytes(report_raw)
        files = {'ACQUISITION_CLAIM.json': claim_blob}
        archive_path = 'archive/' + cfg['original_archive_filename']
        files[archive_path] = api.put_blob(archive_bytes, 'complete-original-provider-ZIP')
        files['ORIGINAL_METADATA.json'] = api.put_blob(metadata_raw, 'original-metadata')
        files['VALIDATION_REPORT.json'] = api.put_blob(report_raw, 'independent-data-validation-report')
        if original is not None:
            inventory_raw = json_bytes({
                'schema': 'p196-r91-original-ZIP-inventory-v1',
                'archive': pin(archive_bytes), 'members': original.inventory,
                'all_CRCs_verified': True, 'all_files_published_unchanged': True,
                'native_processes': 0})
            (output / 'ORIGINAL_INVENTORY.json').write_bytes(inventory_raw)
            files['ORIGINAL_INVENTORY.json'] = api.put_blob(inventory_raw, 'complete-original-inventory')
            for path in sorted(original.files):
                files['original/' + path] = api.put_blob(original.files[path], 'original/' + path)
        # These are exact reviewed collector inputs, never executed original payloads.
        for name, raw in sorted(bodies.items()):
            files['collector_snapshot/' + name] = api.put_blob(raw, 'reviewed-collector-' + name)
        before_final_raw = json_bytes(state)
        files['COLLECTOR_STATE_BEFORE_RESULT_CAS.json'] = api.put_blob(
            before_final_raw, 'data-only-state-before-result-CAS')
        custody_manifest = {
            'schema': 'p196-r91-original-custody-publication-manifest-v1',
            'status': 'ROOT_ACCEPTANCE_REVIEW_READY' if validation_ok else 'ORIGINAL_FAILURE_CUSTODY_ONLY',
            'canonical_acceptance_claimed': False,
            'repository': cfg['repository'], 'branch': cfg['collector_branch'],
            'prefix': cfg['custody_prefix'], 'original_run': cfg['native_run'],
            'native_candidate': cfg['native_candidate'], 'claim_commit': claim_binding['commit'],
            'archive': {'path': archive_path, **pin(archive_bytes)},
            'original_regular_files': len(original.files) if original is not None else None,
            'published_files': {path: {'git_blob': oid, **{
                key: api.created_blobs[oid][key] for key in ('bytes', 'sha256')}}
                for path, oid in sorted(files.items())},
            'original_archive_acquisitions': 1, 'original_log_acquisitions': 0,
            'native_processes': 0, 'native_reruns': 0, 'acceptance_registry_writes': 0,
            'final_update_requires_exact_claim_head': True,
            'all_created_original_blobs_full_readback_exact': True}
        manifest_raw = json_bytes(custody_manifest)
        (output / 'CUSTODY_MANIFEST.json').write_bytes(manifest_raw)
        files['CUSTODY_MANIFEST.json'] = api.put_blob(manifest_raw, 'complete-custody-publication-manifest')
        binding = publish_exact(api, claim_binding['commit'], files, 'complete-original-custody')
        (output / 'FINAL_BINDING.json').write_bytes(json_bytes(binding))
        state['status'] = 'COMPLETE_ORIGINAL_CUSTODY_PUBLISHED_ROOT_REVIEW_PENDING'
        state['final_binding'] = binding
        state['original_validation_passed'] = validation_ok
        state['completed_utc'] = utc_now()
        write_state(output, state)
        print(json.dumps({
            'status': state['status'], 'original_validation_passed': validation_ok,
            'commit': binding['commit'], 'tree': binding['root_tree'],
            'branch': cfg['collector_branch'], 'prefix': cfg['custody_prefix'],
            'original_archive_acquisitions': 1, 'original_log_acquisitions': 0,
            'native_processes': 0, 'canonical_acceptance_claimed': False,
            'report': pin(report_raw), 'archive': pin(archive_bytes)}, sort_keys=True))
        return 0 if validation_ok else 1
    except StopWithoutRetry:
        # No raw exception, response body, authorization header or signed URL is printed.
        print(json.dumps({'status': 'STOPPED_NO_AUTOMATIC_RETRY',
                          'failed_operation': state.get('failed_operation'),
                          'original_archive_request_attempts': state['original_archive_request_attempts'],
                          'original_archives_fully_acquired': state['original_archives_fully_acquired'],
                          'confirmed_branch_head': state.get('confirmed_branch_head'),
                          'native_processes': 0}, sort_keys=True))
        return 2
    except Exception as error:
        state['status'] = 'STOPPED_VALIDATION_OR_ENVIRONMENT_GUARD_NO_RETRY'
        state['failure_class'] = type(error).__name__
        write_state(output, state)
        print(json.dumps({'status': state['status'], 'failure_class': state['failure_class'],
                          'original_archive_request_attempts': state['original_archive_request_attempts'],
                          'confirmed_branch_head': state.get('confirmed_branch_head'),
                          'native_processes': 0}, sort_keys=True))
        return 3

if __name__ == '__main__':
    sys.dont_write_bytecode = True
    raise SystemExit(main())
