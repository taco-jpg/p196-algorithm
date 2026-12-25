"""Read only the accepted four-module/sixteen-endpoint normalization evidence.
No compiler, kernel checker, solver, trajectory, or prior control is invoked.
"""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
PROJECT = 'AnchoredSuccessorOrder'
SCHEMA = 'p196-anchored-successor-proof-pin-v1'
PROOF_DIRECTORY = 'dfa196_search/anchored_successor_proof'
IDENTITY_FILE = 'anchored_successor_gate_identity.json'
PIN_FILE = 'anchored_successor_gate_pin.json'
PUBLICATION_COMMIT = '7f6ae596a9f1e2574e7b4665977bb80968f33970'
ORIGINAL_ROOT = '/workspace/scratch/41adaf5a294f'
ORIGINAL_BASE = ORIGINAL_ROOT + '/anchored_successor_normalization/native/lean'
ORIGINAL_TOOLCHAIN = ORIGINAL_ROOT + '/anchored_successor_normalization/toolchain/lean-4.19.0-linux'
ORIGINAL_CHECKER = ORIGINAL_ROOT + '/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
MEMORY_LIMIT = 8 * 1024**3
ALLOWED_AXIOMS = {'propext','Classical.choice','Quot.sound'}
EMPTY_SHA = hashlib.sha256(b'').hexdigest()
PROOF_FIELDS = ('source','object','compile_receipt','compile_log','source_snapshot',
                'invocation_receipt','official_receipt','replay_log','audit_source','audit_log')
PRIMARY_SHA = 'd5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa'
PLAN_SHA = 'c257e11c543d7d372c09298cb2d5a21fa8c8cb044592a64be759b8251d48eb9f'
IMPORTS_SHA = '7cc231ad930dc1c05d5894d1b68b442938e42f770282bbf374b3fa68a161686d'
PROTECTED_SHA = 'f7acb3d4489980aca8eda2adba2a3c82cbcc7867e0b85ccc23bb7e3774fa534f'
SPECS = json.loads('[{"short":"Permutation","module":"P196.FoldedDFAMonitor.AnchoredSuccessorOrder.Permutation","source":"333251be61a14f3c8578c33de5d0611fce6750eabb7ef0d4e63e4449717dedc6","object":"670fcb78625abf3794029d312184357c9cdbbb39f0fdc756be1ae1fe27121fa0","object_bytes":457792,"harness":"388de83d3104857dfb751843beab323b0294120cd4046268ab0b3a0303def305","endpoints":["Agent104.DFASafety.AnchoredSuccessorOrder.exists_anchored_scan_permutation"]},{"short":"OriginalInvariant","module":"P196.FoldedDFAMonitor.AnchoredSuccessorOrder.OriginalInvariant","source":"57560daeb54f83b2ba48f95ca102a5568737c630817b91bdfb4ff9162a68ae57","object":"ab88cda8ba1fdb71209f6a6470939b67993bb623f311ab9be08ecbfc48312231","object_bytes":352040,"harness":"388de83d3104857dfb751843beab323b0294120cd4046268ab0b3a0303def305","endpoints":["Agent104.DFASafety.AnchoredSuccessorOrder.anchoredSuccessorList_length","Agent104.DFASafety.AnchoredSuccessorOrder.anchoredSuccessor_at","Agent104.DFASafety.AnchoredSuccessorOrder.anchoredSuccessor_relabel","Agent104.DFASafety.AnchoredSuccessorOrder.pinned_prefix_run","Agent104.DFASafety.AnchoredSuccessorOrder.exists_anchored_ordered_relabeling","Agent104.DFASafety.AnchoredSuccessorOrder.exists_pinned_ordered_normal_form","Agent104.DFASafety.AnchoredSuccessorOrder.exists_original_ordered_normal_form","Agent104.DFASafety.AnchoredSuccessorOrder.ordered_native_existence_iff"]},{"short":"PrefixSeen","module":"P196.FoldedDFAMonitor.AnchoredSuccessorOrder.PrefixSeen","source":"9752d747da3c2daec1fafba2e5ac6fd1952eadd885963d6887b1bfc17d74b58c","object":"844a82851118564def42808bc1ce2d067b0ac83f71a3626747487d7acaa27334","object_bytes":236048,"harness":"388de83d3104857dfb751843beab323b0294120cd4046268ab0b3a0303def305","endpoints":["Agent104.DFASafety.AnchoredSuccessorOrder.prefixSeen_succ","Agent104.DFASafety.AnchoredSuccessorOrder.prefix_seen_exact","Agent104.DFASafety.AnchoredSuccessorOrder.scanOrder_iff_prefixSeenConstraints","Agent104.DFASafety.AnchoredSuccessorOrder.original_ordered_iff_prefixSeenConstraints","Agent104.DFASafety.AnchoredSuccessorOrder.exists_original_prefixSeen_normal_form"]},{"short":"NativeConstraintTransport","module":"P196.FoldedDFAMonitor.AnchoredSuccessorOrder.NativeConstraintTransport","source":"65e881392546c278fb7025e4fc0580d780835ac1eea3270a3d9729e8c4a56d16","object":"e7288e5532b205300efc01bba3a2cb31773842c20c1fe464f47b08012e223991","object_bytes":41904,"harness":"f3ba8eb57f849e73278fce888f923cca41abc7e287107b6a5c6af40622ba783b","endpoints":["Agent104.DFASafety.AnchoredSuccessorOrder.pinned_prefix_eq_iff","Agent104.DFASafety.AnchoredSuccessorOrder.pinned_prefix_ne_iff"]}]')
PROVENANCE = json.loads('{"sdk":{"relative":"provenance/recovery/sdk_restore_receipt.json","sha256":"a7e560076300c0803cc22748ed4105aae67172c24ef1b8a2f01eb22522d9236d","bytes":700},"checker":{"relative":"provenance/recovery/checker_restore_receipt.json","sha256":"d38d0b1ec22b61f4a7f047a670c9209e65f622e0d28f05eb49f475280947e0f1","bytes":6431},"helper":{"relative":"provenance/official_gate/replay_owned_module.py","sha256":"6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c","bytes":7552},"helper_original":{"relative":"provenance/official_gate/replay_owned_module.original.py.txt","sha256":"6503e88b183ac28bbbb9ac504422d5739adbb13351175787ea2accc54e5d2701","bytes":7565},"wrapper":{"relative":"provenance/official_gate/run_first_replay.py","sha256":"6435b2a885ffd356186ff1e7f2d4f8c948ffa155cfb9d223578f0eb6d6a574e1","bytes":9840},"helper_derivation":{"relative":"provenance/official_gate/helper_derivation.json","sha256":"4c75319ec11f90598bbda5b578f8eb8f49ecf647b33bc706db3f8171bd2d7802","bytes":529},"replay_review":{"relative":"provenance/official_gate/independent_replay_review.json","sha256":"25984a36f411bdb4e15e41453baf7f6c5cc5add6060dddce4f37e4e0269ade30","bytes":3672},"acceptance_review":{"relative":"reviews/independent_acceptance_readback.json","sha256":"46db89385b8ec5e3b57a00b2c49d23b0fef797dfd330377944598cb5e9d8bd8e","bytes":7036},"compile_three":{"relative":"tools/compile_three_modules.py.txt","sha256":"388de83d3104857dfb751843beab323b0294120cd4046268ab0b3a0303def305","bytes":7191},"compile_four":{"relative":"tools/compile_four_modules.py.txt","sha256":"f3ba8eb57f849e73278fce888f923cca41abc7e287107b6a5c6af40622ba783b","bytes":7265},"helper_diff":{"relative":"provenance/official_gate/helper_derivation.diff","sha256":"5c12ca61a581e802e02cdd50e3719999d76ee14512ec33a4618ba510089bb734","bytes":1021},"source_review":{"relative":"provenance/independent_source_review.json","sha256":"8a45b19f3ae8afd45a597396316c6f60a3bc5e6d63248c2e8a436eeb38d76f7c","bytes":2809},"proof_repairs":{"relative":"provenance/source_repairs/proof_repairs.json","sha256":"44b98a6f93a25c0b6a880551dec4a3eb797221e1d5df736e6cfa42097368cf40","bytes":936},"transport_addition":{"relative":"provenance/source_repairs/native_transport_addition.json","sha256":"db3c88e40a6a193709012791b733bd593869a9c81179255c0ecf1735091af586","bytes":675},"preofficial_publication":{"relative":"provenance/preofficial_publication_readback.json","sha256":"3d43b9cc74705d9dd6303de535897148b2f3b7adbec14613fbace29c03279cf1","bytes":4021}}')

def need(ok, message):
    if not ok:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def _path(root, relative):
    need(isinstance(relative, str) and "\\" not in relative,
         "A literal relative proof path is required")
    p = PurePosixPath(relative)
    need(relative == p.as_posix() and not p.is_absolute() and
         p.parts and all(part not in ("", ".", "..") for part in p.parts),
         "Unsafe proof path")
    result = root.joinpath(*p.parts)
    need(result.resolve().is_relative_to(root.resolve()),
         "Proof evidence leaves its owned directory")
    return result

def _raw(root, entry, expected=None, proof=False):
    need(isinstance(entry, dict) and set(entry) == {"path", "bytes", "sha256"},
         "Exact raw-file binding is required")
    need(type(entry["bytes"]) is int and entry["bytes"] > 0 and
         isinstance(entry["sha256"], str) and
         re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) and
         entry["sha256"] != EMPTY_SHA, "Empty or malformed evidence binding")
    if proof:
        need(entry["path"].startswith(PROOF_DIRECTORY + "/"),
             "New evidence must remain in the owned proof directory")
    if expected is not None:
        need(entry["sha256"] == expected, "Reviewed evidence identity changed")
    path = _path(root, entry["path"])
    need(path.is_file() and path.stat().st_size == entry["bytes"],
         "Bound evidence is absent or has another size: " + entry["path"])
    raw = path.read_bytes()
    need(len(raw) == entry["bytes"] and digest(raw) == entry["sha256"],
         "Bound evidence bytes changed: " + entry["path"])
    return raw

def _json(root, entry, expected=None, proof=False):
    return json.loads(_raw(root, entry, expected, proof))

def _audit(raw, endpoints):
    observed = {}
    order = []
    text = raw.decode("utf-8")
    position = 0
    pattern = re.compile(
        r"\s*'([^'\r\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*")
    while position < len(text):
        match = pattern.match(text, position)
        need(match is not None, "Unexpected fresh axiom-audit output")
        name, values = match.groups()
        need(name not in observed, "Duplicate axiom-audit endpoint")
        axioms = [] if values is None else [v.strip() for v in values.split(",") if v.strip()]
        need(len(axioms) == len(set(axioms)) and set(axioms) <= ALLOWED_AXIOMS,
             "Unapproved or duplicate axiom")
        observed[name] = axioms
        order.append(name)
        position = match.end()
    need(order == endpoints, "Fresh axiom audit does not cover the exact ordered endpoints")
    return observed

def _write_new(root, relative, raw):
    target = _path(root, relative)
    target.parent.mkdir(parents=True, exist_ok=True)
    need(target.resolve().is_relative_to(root.resolve()), "Copy target leaves owned run directory")
    with target.open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())

def _file_map(short, module):
    stem = 'lean/' + module.replace('.', '/')
    base = 'evidence/' + short + '/'
    return {'source':stem + '.lean', 'object':stem + '.olean',
            'compile_receipt':base + 'compile_receipt.json', 'compile_log':base + 'compiler.log',
            'source_snapshot':base + 'source.lean.snapshot', 'invocation_receipt':base + 'invocation.json',
            'official_receipt':base + 'official/receipt.json', 'replay_log':base + 'official/official_kernel_replay.log',
            'audit_source':base + 'official/AxiomAudit.lean', 'audit_log':base + 'official/imported_axiom_audit.log'}

def _copy_path(relative):
    return PROOF_DIRECTORY + '/' + relative + ('.txt' if relative.endswith('.lean') else '')

def _fixed(root, entry, relative, expected):
    need(entry['path'] == _copy_path(relative), 'Fixed evidence path changed')
    return _raw(root, entry, expected, True)

def _imports(restoration, snapshot):
    need(restoration['status'] == 'PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS' and
         restoration['module_count'] == 42 and len(restoration['modules']) == 42 and
         len(restoration['protected_files']) == 126 and
         restoration['compile_calls'] == restoration['kernel_replays'] == restoration['ledger_writes'] == 0 and
         restoration['source_bundle_manifest_sha256'] == '9888504514086269e9bc9acd783583e9390dde1856f9e4f04b0d5b909689c956' and
         restoration['archive_sha256'] == '65b9c0f2f9bc5cd53844e8cdccab90b62ddf778013805fa5055e98824d8f3949',
         'The exact retained import restoration is required')
    need(len(snapshot) == 153, 'Exact protected-file union required')
    protected = {}
    for row in restoration['protected_files']:
        path = row['path']
        need(path.startswith(ORIGINAL_ROOT + '/'), 'Historical import root changed')
        relative = path[len(ORIGINAL_ROOT) + 1:]
        need(path not in protected and snapshot.get(relative) == row['sha256'],
             'Imported source/object/trace protection changed')
        protected[path] = row['sha256']
    imports = {}
    for row in restoration['modules']:
        module = row['module']
        objects = [x for x in row['files'] if x['path'].endswith('.olean')]
        traces = [x for x in row['files'] if x['path'].endswith('.trace')]
        need(module not in imports and len(objects) == len(traces) == 1,
             'One source-bound object and trace per imported module required')
        stem = ORIGINAL_ROOT + '/anchored_successor_normalization/native/lean/' + module.replace('.', '/')
        need(protected.get(stem + '.lean') == row['source_sha256'] and
             protected.get(stem + '.olean') == objects[0]['sha256'] and
             protected.get(stem + '.trace') == traces[0]['sha256'],
             'Import record differs from exact protected files')
        imports[module] = {'source':row['source_sha256'], 'object':objects[0]['sha256'],
                           'imports':[x for x in row['imports'] if x.startswith('P196.')]}
    return imports, protected

def _closure(target, imports, sources):
    all_modules = dict(imports)
    for spec in SPECS:
        names = []
        for line in sources[spec['short']].decode('utf-8').splitlines():
            if line.startswith('import '):
                names.extend(x for x in line[7:].split() if x.startswith('P196.'))
        all_modules[spec['module']] = {'source':spec['source'], 'object':spec['object'], 'imports':names}
    result, todo = {}, [target]
    while todo:
        module = todo.pop()
        if module in result: continue
        need(module in all_modules, 'Unbound imported module')
        row = all_modules[module]
        result[module] = {'source':row['source'], 'object':row['object']}
        todo.extend(row['imports'])
    return result

def _module(root, spec, proof, report, closure, protected, snapshot):
    need(set(proof) == {'module','endpoints',*PROOF_FIELDS}, 'Missing or extra proof component')
    need(proof['module'] == spec['module'] and proof['endpoints'] == spec['endpoints'],
         'Exact module/endpoint scope changed')
    recorded = {x['path']:x for x in report['files']}
    need(len(recorded) == len(report['files']) == 10, 'Exact original export components required')
    raw = {}
    for field, relative in _file_map(spec['short'], spec['module']).items():
        expected = recorded[relative]
        need(proof[field]['bytes'] == expected['bytes'] and proof[field]['sha256'] == expected['sha256'],
             'Evidence differs from its immutable primary report')
        raw[field] = _fixed(root, proof[field], relative, expected['sha256'])
    need(proof['source']['sha256'] == proof['source_snapshot']['sha256'] == spec['source'] and
         proof['object']['sha256'] == spec['object'] and
         len(raw['object']) == spec['object_bytes'] >= 64 and raw['object'].startswith(b'olean'),
         'Exact nonempty accepted source/object required')
    cr = json.loads(raw['compile_receipt'])
    need(cr['schema'] == 'p196-owned-new-module-local-compile-v2' and
         cr['status'] == 'COMPILER_SUCCESS' and type(cr['returncode']) is int and cr['returncode'] == 0 and
         cr['module'] == spec['module'] and cr['source_sha256'] == spec['source'] and
         cr['object_sha256'] == spec['object'] and cr['object_bytes'] == spec['object_bytes'] and
         cr['compiler_log_sha256'] == proof['compile_log']['sha256'] and
         cr['harness_sha256'] == spec['harness'] and cr['compiler_sha256'] == COMPILER_SHA and
         cr['official_replay'] is False and cr['old_import_build'] is False and
         cr['virtual_memory_limit_bytes'] == MEMORY_LIMIT and 0 < cr['timeout_seconds'] <= 1200,
         'Strict successful original compile evidence required')
    need(cr['protected_inputs_unchanged'] is True and cr['protected_inputs_before'] == cr['protected_inputs_after'] and
         all(cr['protected_inputs_before'].get(p) == h for p,h in protected.items()),
         'Compile changed a protected accepted import')
    cmd = cr['command']
    need(len(cmd) == 7 and cmd[0] == ORIGINAL_TOOLCHAIN + '/bin/lean' and
         cmd[1:5] == ['-j1','-s262144','-DwarningAsError=true','-o'] and
         cmd[-1] == ORIGINAL_BASE + '/' + spec['module'].replace('.', '/') + '.lean' and
         cr['LEAN_SYSROOT'] == ORIGINAL_TOOLCHAIN and cr['LEAN_PATH'] == ORIGINAL_BASE,
         'Original strict compile command/runtime differs')
    official = json.loads(raw['official_receipt'])
    need(official['schema'] == 'p196-new-transport-first-official-replay-v1' and
         official['status'] == 'PASS' and official['module'] == spec['module'] and
         official['endpoints'] == spec['endpoints'] and official['before'] == official['after'] == closure and
         official['source_recompile'] is False and official['checker_sha256'] == CHECKER_SHA and
         official['compiler_sha256'] == COMPILER_SHA and official['address_space_limit_bytes'] == MEMORY_LIMIT and
         official['timeout_per_step'] == 1200 and official['environment']['LEAN_NUM_THREADS'] == '1' and
         official['environment']['LEAN_PATH'] == ORIGINAL_BASE,
         'Complete exact same-object replay and closure required')
    steps = official['steps']
    need(len(steps) == 2 and [x['stage'] for x in steps] == ['official_kernel_replay','imported_axiom_audit'] and
         all(type(x['returncode']) is int and x['returncode'] == 0 for x in steps),
         'Both original official stages must have completed')
    replay, audit = steps
    need(replay['command'] == [ORIGINAL_CHECKER,'--verbose',spec['module']] and
         replay['log_sha256'] == proof['replay_log']['sha256'] and
         raw['replay_log'].decode('utf-8').strip() == 'replaying ' + spec['module'],
         'Exact official replay target/log changed')
    need(len(audit['command']) == 5 and audit['command'][:4] ==
         [ORIGINAL_TOOLCHAIN + '/bin/lean','-j1','-s65536','-DwarningAsError=true'] and
         Path(audit['command'][4]).name == 'AxiomAudit.lean' and
         audit['log_sha256'] == proof['audit_log']['sha256'], 'Exact fresh audit command/log changed')
    query = 'import ' + spec['module'] + '\n' + ''.join('#print axioms ' + e + '\n' for e in spec['endpoints'])
    need(raw['audit_source'] == query.encode('utf-8'), 'Exact fresh imported audit query required')
    axioms = _audit(raw['audit_log'], spec['endpoints'])
    invocation = json.loads(raw['invocation_receipt'])
    need(invocation['status'] == 'PASS' and invocation['module'] == spec['module'] and
         invocation['plan_sha256'] == PLAN_SHA and invocation['wrapper_sha256'] == PROVENANCE['wrapper']['sha256'] and
         invocation['helper_sha256'] == PROVENANCE['helper']['sha256'] and
         invocation['LEAN_SYSROOT'] == ORIGINAL_TOOLCHAIN and invocation['expected_closure'] == closure and
         invocation['protected_before'] == invocation['protected_after'] == snapshot and
         invocation['official_receipt_sha256'] == proof['official_receipt']['sha256'] and
         invocation['ordered_axiom_audit'] == axioms and invocation['source_recompile'] is False and
         invocation['accepted_import_replays'] == 0 and invocation['official_replays'] == 1 and
         invocation['fresh_endpoint_audits'] == len(spec['endpoints']),
         'Exact completed independently reviewed invocation required')
    need(report['source_sha256'] == spec['source'] and report['object_sha256'] == spec['object'] and
         report['object_bytes'] == spec['object_bytes'] and report['endpoints'] == spec['endpoints'] and
         report['axioms'] == axioms and report['first_official_replay'] is True and
         report['compile_receipt_sha256'] == proof['compile_receipt']['sha256'] and
         report['official_receipt_sha256'] == proof['official_receipt']['sha256'] and
         report['invocation_receipt_sha256'] == proof['invocation_receipt']['sha256'],
         'Primary report differs from actual completed stages')
    return {'source_sha256':spec['source'],'object_sha256':spec['object'],'object_bytes':spec['object_bytes'],
            'compile_receipt_sha256':proof['compile_receipt']['sha256'],
            'official_receipt_sha256':proof['official_receipt']['sha256'],
            'invocation_receipt_sha256':proof['invocation_receipt']['sha256'],
            'endpoints':spec['endpoints'],'observed_axioms':axioms,'closure_modules':len(closure)}

def check_gate(root, pin):
    root = Path(root).resolve()
    need(isinstance(pin,dict) and set(pin) == {'schema','status','project','module_count','endpoint_count',
         'publication_commit','guard','report','plan','accepted_imports','protected_snapshot','provenance','proofs'},
         'Exact complete four-module proof pin required')
    need(pin['schema'] == SCHEMA and pin['status'] == 'FULL_KERNEL_PASS' and pin['project'] == PROJECT and
         type(pin['module_count']) is int and pin['module_count'] == 4 and
         type(pin['endpoint_count']) is int and pin['endpoint_count'] == 16 and
         pin['publication_commit'] == PUBLICATION_COMMIT, 'Accepted four-module/16-endpoint scope changed')
    need(pin['guard']['path'] == 'dfa196_search/anchored_successor_gate.py', 'Native guard path changed')
    _raw(root,pin['guard'],digest(Path(__file__).read_bytes()))
    report = json.loads(_fixed(root,pin['report'],'verification.json',PRIMARY_SHA))
    plan = json.loads(_fixed(root,pin['plan'],'provenance/official_gate/plan.json',PLAN_SHA))
    restoration = json.loads(_fixed(root,pin['accepted_imports'],'provenance/recovery/accepted_imports_restoration.json',IMPORTS_SHA))
    snapshot = json.loads(_fixed(root,pin['protected_snapshot'],'protected_files.json',PROTECTED_SHA))
    need(report['status'] == 'PASS' and report['module_count'] == report['fresh_kernel_replays'] == 4 and
         report['fresh_endpoint_audits'] == 16 and report['axiom_free_endpoints'] == 3 and report['incomplete_modules'] == 0 and
         report['accepted_dependency_modules'] == 42 and report['accepted_dependency_compiles'] ==
         report['accepted_dependency_replays'] == report['source_recompiles_during_official_gate'] ==
         report['native_queries'] == report['ledger_writes'] == 0 and
         report['compiler_sha256'] == COMPILER_SHA and report['checker_sha256'] == CHECKER_SHA and
         report['protected_file_count'] == 153 and report['logical_module_union_count'] == 46 and
         report['plan_sha256'] == PLAN_SHA and report['wrapper_sha256'] == PROVENANCE['wrapper']['sha256'] and
         report['helper_sha256'] == PROVENANCE['helper']['sha256'] and
         report['reachability_or_all_states_used_assumption'] is False and
         report['invariant_existence_asserted'] is False and report['all_time_196_claim'] is False,
         'Actual original full verification report required')
    need(plan['module_count'] == 4 and plan['endpoint_count'] == 16 and plan['source_recompile'] is False and
         plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0,
         'Original first-replay plan differs')
    need(set(pin['provenance']) == set(PROVENANCE), 'Complete proof provenance required')
    provenance = {}
    for key, spec in PROVENANCE.items():
        need(pin['provenance'][key]['bytes'] == spec['bytes'], 'Provenance byte count changed')
        provenance[key] = _fixed(root,pin['provenance'][key],spec['relative'],spec['sha256'])
    sdk, checker = json.loads(provenance['sdk']), json.loads(provenance['checker'])
    need(sdk['status'] == 'PASS_EXACT_SDK_RESTORATION' and sdk['lean_sha256'] == COMPILER_SHA and
         sdk['compile_calls'] == sdk['kernel_replays'] == 0 and
         checker['status'] == 'PASS_EXACT_CHECKER_RESTORATION' and checker['checker_sha256'] == CHECKER_SHA and
         checker['compile_calls'] == checker['kernel_replays'] == 0, 'Exact restored runtime provenance required')
    imports, protected = _imports(restoration,snapshot)
    need(set(pin['proofs']) == {x['short'] for x in SPECS}, 'Exact new proof set required')
    sources = {x['short']:_raw(root,pin['proofs'][x['short']]['source'],x['source'],True) for x in SPECS}
    report_rows = {x['module']:x for x in report['modules']}
    need(len(report_rows) == len(report['modules']) == 4, 'Primary module list changed')
    closures = {x['short']:_closure(x['module'],imports,sources) for x in SPECS}
    summaries = {x['short']:_module(root,x,pin['proofs'][x['short']],report_rows[x['module']],
                 closures[x['short']],protected,snapshot) for x in SPECS}
    need(len(set().union(*(set(c) for c in closures.values()))) == 46 and
         [len(closures[x['short']]) for x in SPECS] == [16,44,45,45], 'Exact logical import closure changed')
    return {'status':'PASS_BOUND_ANCHORED_SUCCESSOR_NORMALIZATION','project':PROJECT,'modules':4,'endpoints':16,
            'source_sha256':{x['module']:x['source'] for x in SPECS},
            'object_sha256':{x['module']:x['object'] for x in SPECS},
            'primary_report_sha256':PRIMARY_SHA,'accepted_imports_sha256':IMPORTS_SHA,
            'protected_snapshot_sha256':PROTECTED_SHA,'protected_files':153,'logical_module_union':46,
            'official_receipt_sha256':{k:v['official_receipt_sha256'] for k,v in summaries.items()},
            'normalization':{'minimum_states':20,'fixed_anchor_labels':20,'scan_positions':380,'letters':19,
                'first_free_label':20,'full_word_language_preserved':True,'original_Closed_Safe_seed_preserved':True,
                'arbitrary_prefix_fixed_target_equality_and_inequality_preserved':True,
                'prefix_seen_equivalence':True,'requires_reachability':False,'requires_all_states_used':False},
            'lean_replayed_here':False,'constructor_queries':0,'whole_repository_verification':False}

def _entries(pin):
    entries = [pin[k] for k in ['guard','report','plan','accepted_imports','protected_snapshot']]
    entries.extend(pin['provenance'].values())
    for spec in SPECS: entries.extend(pin['proofs'][spec['short']][k] for k in PROOF_FIELDS)
    result = {}
    for entry in entries:
        path = entry['path']
        need(path not in result or result[path] == entry, 'Conflicting exact proof paths')
        result[path] = entry
    need(len(result) == 60, 'Complete copied proof evidence set required')
    return list(result.values())

def copy_gate_receipts(root, run_dir, pin):
    root, run_dir = Path(root).resolve(), Path(run_dir).resolve()
    identity = check_gate(root,pin)
    for entry in _entries(pin): _write_new(run_dir,entry['path'],_raw(root,entry))
    _write_new(run_dir,PIN_FILE,(json.dumps(pin,sort_keys=True,indent=2)+'\n').encode())
    _write_new(run_dir,IDENTITY_FILE,(json.dumps(identity,sort_keys=True,indent=2)+'\n').encode())
    return identity

def check_run_gate(run_dir, pin):
    run_dir = Path(run_dir).resolve()
    need(json.dumps(json.loads(_path(run_dir,PIN_FILE).read_bytes()),sort_keys=True,separators=(',',':'),allow_nan=False) ==
         json.dumps(pin,sort_keys=True,separators=(',',':'),allow_nan=False), 'Copied exact proof pin changed')
    identity = check_gate(run_dir,pin)
    need(json.dumps(json.loads(_path(run_dir,IDENTITY_FILE).read_bytes()),sort_keys=True,separators=(',',':'),allow_nan=False) ==
         json.dumps(identity,sort_keys=True,separators=(',',':'),allow_nan=False), 'Copied proof completion identity changed')
    return identity
