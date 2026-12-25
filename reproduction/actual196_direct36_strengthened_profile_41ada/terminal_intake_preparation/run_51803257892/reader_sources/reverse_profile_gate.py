"""Bind actual ProfileCollectorReverse1/4 acceptance for the P196 native constructor.
This reads original proof evidence only; it never invokes Lean, a solver, or a checker.
The original profile1/9, tail2/19, incoming9/62, anchored4/16 and reachable4/10 gates remain separate.
"""
from pathlib import Path, PurePosixPath
import hashlib, json, os, re

SCHEMA = 'p196-reverse-profile-proof-pin-v1'
PROJECT = 'ProfileCollectorReverse'
PROOF_DIRECTORY = 'dfa196_search/reverse_profile_proof'
PIN_FILE = 'reverse_profile_gate_pin.json'
IDENTITY_FILE = 'reverse_profile_gate_identity.json'
EMPTY_SHA = 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
MEMORY_LIMIT = 8589934592
ORIGINAL_BASE = '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean'
ORIGINAL_TOOLCHAIN = '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux'
ORIGINAL_CHECKER = '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
INVENTORY_SHA = '57853e8a89fc4650dcb98aa0964d8f894b9002a0a3f035b3279521e4afdf7ddc'
RESTORATION_SHA = '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
PUBLICATION_COMMITS = {'collector_reverse': '4f58138e22898ba471bd0df84f1372599e45c7ac'}
PROOF_FIELDS = ['source', 'object', 'compile_receipt', 'compile_log', 'source_snapshot', 'invocation_receipt', 'official_receipt', 'replay_log', 'audit_source', 'audit_log']
SPECS = [{'short': 'ProfileCollectorReverse', 'module': 'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse', 'group': 'collector_reverse', 'source': '1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c', 'object': '053a8804cab5cf9a8d3e3ecc11ead5ebb68b18f62778979a02f77dbc4cff3137', 'object_bytes': 136856, 'endpoints': ['Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse.group_reverse_clause_iff', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse.route_reverse_clause_iff', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse.canonical_reverse_rows', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse.concrete_profile_reverse_witness'], 'harness': '40c3ce886873e6c8f20cc7c209d7a1a6becd2e1c4bcb30a5887ebf66e1ab7cb5', 'compile_command': ['/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean', '-j1', '-s262144', '-DwarningAsError=true', '-o', '/tmp/p196_profile_collector_reverse_compile_staging/ProfileCollectorReverse/attempt_0002/module.olean', '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileCollectorReverse.lean'], 'closure_modules': 78, 'file_sha256': {'source': '1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c', 'object': '053a8804cab5cf9a8d3e3ecc11ead5ebb68b18f62778979a02f77dbc4cff3137', 'compile_receipt': 'c19a1c8000ce0080de8d78cc771b62b563b673b96f572417715d31a8cc6a9a0e', 'compile_log': '7a97eca2c35b44cc63a23647ee4a13ab1f41fce2a330374617c936d4719116ff', 'source_snapshot': '1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c', 'invocation_receipt': '751728ebee6d1390c2a3a3135751fa6581f0a83a83097c802c9d7f7f6c10c72c', 'official_receipt': '4c8c15b38e7c1b95de71e206d8efc91339a23af83ec6f447153bcffc3934ffbd', 'replay_log': 'a7ef2681a8600f6c9b319ada90fbd611034b0bc85c51649517ce975041e3dbac', 'audit_source': '0f945c7c14e659277573ffe8785b3e909243d4a295aff6e067c99ba07fb17e79', 'audit_log': '7a97eca2c35b44cc63a23647ee4a13ab1f41fce2a330374617c936d4719116ff'}}]
GROUPS = {'collector_reverse': {'modules': 1, 'endpoints': 4, 'imports': 77, 'protected_files': 816, 'report_sha256': '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b', 'plan_sha256': '874131bb1c7a5c714cbd9810fb96f32afa987630a94cc46ae01a2289eab6939d', 'wrapper_sha256': '07517a53fae8e8e8cc2d69b5c9d7c74f5290d558fac68364d836db30dc0a2807', 'review_sha256': '79fa3bb21e4fc4e554b96bb7211235b2fdd8e582b93eb4f5570280f57b5d5e9f', 'review_status': 'PASS_PROFILE_COLLECTOR_REVERSE_FIRST_REPLAY_SOURCE_REVIEW', 'snapshot_sha256': '67d1be8911b8c4fbb29a5b54441b4e2b98167e48cc34ec15850bb6b886681261', 'harness_sha256': '40c3ce886873e6c8f20cc7c209d7a1a6becd2e1c4bcb30a5887ebf66e1ab7cb5'}}
RUNTIME = {'sdk': {'relative': 'provenance/sdk_restore_receipt.json', 'sha256': 'a7e560076300c0803cc22748ed4105aae67172c24ef1b8a2f01eb22522d9236d'}, 'checker': {'relative': 'provenance/checker_restore_receipt.json', 'sha256': 'd38d0b1ec22b61f4a7f047a670c9209e65f622e0d28f05eb49f475280947e0f1'}, 'official_helper': {'relative': 'provenance/replay_owned_module.py.txt', 'sha256': '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'}}
DEPENDENCIES = {'profile_report': {'relative': 'dependencies/profile_witness_1_9_verification.json', 'sha256': 'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'}, 'profile_pin': {'relative': 'dependencies/inactive_profile_1_9_pin.json', 'sha256': '63245a3e353e15f3d577d5f31e0f7326ff1c5ee85df45f90ede9104b144491ee'}, 'native_report': {'relative': 'dependencies/native_witness_1_5_verification.json', 'sha256': '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38'}, 'tail_pin': {'relative': 'dependencies/inactive_tail_2_19_pin.json', 'sha256': 'e8b92694b74b3c6c19f2305ae8288c6b2461ea77437a357703d4f2f5a0776ac9'}, 'incoming_pin': {'relative': 'dependencies/incoming_profile_9_62_pin.json', 'sha256': '2d29824216af8a8b13b9bee7176493d33464cc6fea4a21478ca913f66d513c78'}, 'factoring_manifest': {'relative': 'dependencies/factoring_5_accepted_objects.json', 'sha256': 'a05489e7967057e07dcb57faa86af0303d74350dd909a74cfcec2c9590317fc7'}, 'factoring_report': {'relative': 'dependencies/factoring_5_35_verification.json', 'sha256': 'ebf278d043ec46d3600922adecdcb6023be58ec4f66afeb1f6da14a63ba1d7ea'}}
ALLOWED_AXIOMS = {'propext','Classical.choice','Quot.sound'}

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

def _inventory(data):
    need(data['schema'] == 'p196-profile-collector-reverse-import-inventory-v1' and
         data['status'] == 'EXACT_ACCEPTED_SOURCE_OBJECT_READBACK_NO_PROOF_EXECUTION' and
         data['prospective_total_module_closure'] == 78 and data['accepted_dependency_modules'] == 77 and
         data['accepted_dependency_compiles'] == data['accepted_dependency_replays'] == data['ledger_writes'] == 0 and
         data['direct_imports'] == ['P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailProfileWitness'] and
         data['primary_report'] == {'bytes':162881,'git_blob':'d683d0345f9bdcef2bb7710d4d78bcbc47202daa',
             'path':'accepted_api/profile_witness_verification.json',
             'sha256':DEPENDENCIES['profile_report']['sha256']},
         'Exact source-bound77-import reverse-collector inventory required')
    result, seen = {}, set()
    for row in data['modules']:
        module = row['module']
        need(module not in seen and module.startswith('P196.') and module != SPECS[0]['module'],
             'Duplicate, new-target or foreign imported module')
        seen.add(module)
        need(all(name.startswith('P196.') for name in row['direct_p196_imports']),
             'Original direct P196 import edges')
        stem = 'anchored_successor_normalization/native/lean/' + module.replace('.', '/')
        need(row['source'] == stem+'.lean' and row['object'] == stem+'.olean' and
             type(row['source_bytes']) is int and row['source_bytes'] > 0 and
             type(row['object_bytes']) is int and row['object_bytes'] >= 64,
             'Original imported source/object relative paths and sizes')
        need(re.fullmatch(r'[0-9a-f]{64}', row['source_sha256']) and
             re.fullmatch(r'[0-9a-f]{64}', row['object_sha256']), 'Imported source/object pins')
        result[module] = {'source':row['source_sha256'],'object':row['object_sha256'],
                          'imports':row['direct_p196_imports']}
    need(len(seen) == len(result) == 77, 'Exactly77 previously accepted imports')
    return result

def _restoration(data, imports):
    need(data['schema'] == 'p196-profile-witness-nine-accepted-imports-restoration-v1' and
         data['status'] == 'PASS_EXACT_SOURCE_OBJECT_RESTORATION' and
         data['complete_closure_count'] == 77 and data['complete_dependency_count'] == 76 and
         data['module_count'] == 9 and len(data['modules']) == len(set(data['modules'])) == 9 and
         len(data['protected_files']) == 18 and
         data['source_compilations'] == data['official_replays'] == data['finite_table_rechecks'] ==
         data['ledger_writes'] == data['solver_queries'] == 0 and
         data['historical_keys_or_traces_reassigned'] is False and
         data['prior_protected_inputs_unchanged'] is True and
         data['prior_protected_inputs_before'] == data['prior_protected_inputs_after'] and
         len(data['prior_protected_inputs_before']) == 182,
         'Original additional9-import restoration; no new acceptance or old replay')
    need(data['archive']['sha256'] == 'b794ce5e2285dda86b4e8124146f1bd7ca9a340a802d8a8d2a513f5597f6a08d' and
         data['archive']['bytes'] == 10411984 and data['archive']['crc'] == 'PASS' and
         data['archive']['library_file_id'] == 'libfile_43d9c2ac10b0819181b5b5d5a3d7978f' and
         data['factoring_manifest_sha256'] == DEPENDENCIES['factoring_manifest']['sha256'] and
         data['factoring_report_sha256'] == DEPENDENCIES['factoring_report']['sha256'] and
         data['native_witness_report_sha256'] == DEPENDENCIES['native_report']['sha256'] and
         data['restorer_sha256'] == '3729d3856ecba2ed3ff22a14be06e9e65217212d3161298adaf0287cf34a8282' and
         data['locator_sha256'] == 'f748a34e6dfdc9c480d11ff3041a49b2bff478bd67143cd98a53c261e7626f60',
         'Exact durable factoring objects and original source-bound restoration')
    all_pins = {m:{'source':v['source'],'object':v['object']} for m,v in imports.items()
                if m != 'P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailProfileWitness'}
    need(data['accepted_dependency_identities'] == all_pins, 'All76 restored/existing dependency identities')
    restored = {module:{} for module in data['modules']}
    for row in data['protected_files']:
        module,kind = row['module'],row['kind']
        need(module in restored and module in imports and kind in ('source','object') and
             kind not in restored[module], 'Exact restored source/object pair')
        suffix = '.lean' if kind == 'source' else '.olean'
        need(row['path'] == ORIGINAL_BASE+'/'+module.replace('.','/')+suffix and
             row['sha256'] == imports[module][kind] and type(row['bytes']) is int and row['bytes'] > 0,
             'Restored imported identity differs from compiled closure')
        restored[module][kind] = row['sha256']
    need(all(set(row) == {'source','object'} for row in restored.values()), 'Complete9 restored pairs')
    return restored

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

def _module(root, spec, proof, recorded, closure, report, plan, snapshot):
    need(set(proof) == {'module','endpoints',*PROOF_FIELDS} and
         proof['module'] == spec['module'] and proof['endpoints'] == spec['endpoints'],
         'Exact accepted module and endpoint set')
    raw = {}
    for field, relative in _file_map(spec['short'], spec['module']).items():
        raw[field] = _fixed(root,proof[field],relative,spec['file_sha256'][field])
    need(proof['source']['sha256'] == proof['source_snapshot']['sha256'] == spec['source'] and
         proof['object']['sha256'] == spec['object'] and
         len(raw['object']) == spec['object_bytes'] >= 64 and raw['object'].startswith(b'olean'),
         'Exact accepted source and object')
    cr = json.loads(raw['compile_receipt'])
    need(cr['schema'] == 'p196-owned-new-module-local-compile-v2' and
         cr['status'] == 'COMPILER_SUCCESS' and type(cr['returncode']) is int and cr['returncode'] == 0 and
         cr['module'] == spec['module'] and cr['source_sha256'] == spec['source'] and
         cr['object_sha256'] == spec['object'] and cr['object_bytes'] == spec['object_bytes'] and
         cr['compiler_log_sha256'] == proof['compile_log']['sha256'] and
         cr['harness_sha256'] == spec['harness'] and cr['compiler_sha256'] == COMPILER_SHA and
         cr['official_replay'] is False and cr['old_import_build'] is False and
         cr['virtual_memory_limit_bytes'] == MEMORY_LIMIT and 0 < cr['timeout_seconds'] <= 1200,
         'Actual strict successful compile')
    need(cr['protected_inputs_unchanged'] is True and
         cr['protected_inputs_before'] == cr['protected_inputs_after'], 'Compile changed an input')
    for module, identity in closure.items():
        stem = ORIGINAL_BASE + '/' + module.replace('.', '/')
        need(cr['protected_inputs_before'].get(stem+'.lean') == identity['source'],
             'Compile-time source closure differs')
        if module != spec['module']:
            need(cr['protected_inputs_before'].get(stem+'.olean') == identity['object'],
                 'Compile-time imported object differs')
    need(cr['command'] == spec['compile_command'] and
         cr['command'][0] == ORIGINAL_TOOLCHAIN+'/bin/lean' and
         cr['command'][1] == '-j1' and
         cr['command'][3:5] == ['-DwarningAsError=true','-o'] and
         cr['command'][-1] == ORIGINAL_BASE+'/'+spec['module'].replace('.','/')+'.lean' and
         cr['LEAN_SYSROOT'] == ORIGINAL_TOOLCHAIN and cr['LEAN_PATH'] == ORIGINAL_BASE,
         'Original strict command/runtime binding')
    official = json.loads(raw['official_receipt'])
    need(official['schema'] == 'p196-new-transport-first-official-replay-v1' and
         official['status'] == 'PASS' and official['module'] == spec['module'] and
         official['endpoints'] == spec['endpoints'] and
         official['before'] == official['after'] == closure and
         official['source_recompile'] is False and official['checker_sha256'] == CHECKER_SHA and
         official['compiler_sha256'] == COMPILER_SHA and
         official['address_space_limit_bytes'] == MEMORY_LIMIT and official['timeout_per_step'] == 1200 and
         official['environment']['LEAN_NUM_THREADS'] == '1' and
         official['environment']['LEAN_PATH'] == ORIGINAL_BASE, 'Original same-object official replay')
    steps = official['steps']
    need(len(steps) == 2 and [x['stage'] for x in steps] ==
         ['official_kernel_replay','imported_axiom_audit'] and
         all(type(x['returncode']) is int and x['returncode'] == 0 for x in steps),
         'Both completed official stages')
    replay, audit = steps
    need(replay['command'] == [ORIGINAL_CHECKER,'--verbose',spec['module']] and
         replay['log_sha256'] == proof['replay_log']['sha256'] and
         raw['replay_log'].decode().strip() == 'replaying '+spec['module'], 'Exact replay target/log')
    need(len(audit['command']) == 5 and audit['command'][:4] ==
         [ORIGINAL_TOOLCHAIN+'/bin/lean','-j1','-s65536','-DwarningAsError=true'] and
         Path(audit['command'][4]).name == 'AxiomAudit.lean' and
         audit['log_sha256'] == proof['audit_log']['sha256'], 'Fresh audit command/log')
    query = 'import '+spec['module']+'\n'+''.join('#print axioms '+e+'\n' for e in spec['endpoints'])
    need(raw['audit_source'] == query.encode(), 'Fresh exact imported audit query')
    axioms = _audit(raw['audit_log'],spec['endpoints'])
    invocation = json.loads(raw['invocation_receipt'])
    group = GROUPS[spec['group']]
    need(invocation['status'] == 'PASS' and invocation['module'] == spec['module'] and
         invocation['plan_sha256'] == group['plan_sha256'] and
         invocation['wrapper_sha256'] == group['wrapper_sha256'] and
         invocation['helper_sha256'] == HELPER_SHA and invocation['LEAN_SYSROOT'] == ORIGINAL_TOOLCHAIN and
         invocation['expected_closure'] == closure and
         invocation['protected_before'] == invocation['protected_after'] == snapshot and
         invocation['official_receipt_sha256'] == proof['official_receipt']['sha256'] and
         invocation['ordered_axiom_audit'] == axioms and invocation['source_recompile'] is False and
         invocation['accepted_import_replays'] == 0 and invocation['official_replays'] == 1 and
         invocation['fresh_endpoint_audits'] == len(spec['endpoints']),
         'Completed independently reviewed first invocation')
    need(recorded['source_sha256'] == spec['source'] and recorded['object_sha256'] == spec['object'] and
         recorded['object_bytes'] == spec['object_bytes'] and recorded['endpoints'] == spec['endpoints'] and
         recorded['ordered_axiom_audit'] == axioms and recorded['first_official_replay'] is True and
         recorded['compile_receipt_sha256'] == proof['compile_receipt']['sha256'] and
         recorded['official_receipt_sha256'] == proof['official_receipt']['sha256'] and
         recorded['invocation_receipt_sha256'] == proof['invocation_receipt']['sha256'],
         'Primary report/actual proof identity')
    need(plan['closures'][spec['short']] == closure and len(closure) == spec['closure_modules'],
         'Exact frozen full import closure')
    expected_imports = {module:identity for module,identity in closure.items() if module != spec['module']}
    need(plan['accepted_module_pins'] == report['accepted_module_pins'] == expected_imports and
         len(expected_imports) == GROUPS[spec['group']]['imports'],
         'Primary report and actual plan bind every imported source/object')
    return {'source_sha256':spec['source'],'object_sha256':spec['object'],
            'compile_receipt_sha256':proof['compile_receipt']['sha256'],
            'official_receipt_sha256':proof['official_receipt']['sha256'],
            'invocation_receipt_sha256':proof['invocation_receipt']['sha256'],
            'endpoints':spec['endpoints'],'observed_axioms':axioms,'closure_modules':len(closure)}

def _inherited(root, pin, imports, restoration, restored):
    need(set(pin['dependencies']) == set(DEPENDENCIES), 'Seven exact separate dependency records')
    data = {}
    for name, expected in DEPENDENCIES.items():
        data[name] = json.loads(_fixed(root,pin['dependencies'][name],
                                     expected['relative'],expected['sha256']))
    tail, incoming = data['tail_pin'], data['incoming_pin']
    profile_report, profile_pin = data['profile_report'], data['profile_pin']
    native, factoring, exported = data['native_report'],data['factoring_report'],data['factoring_manifest']
    need(tail['schema'] == 'p196-inactive-tail-proof-pin-v1' and
         tail['status'] == 'FULL_KERNEL_PASS' and tail['project'] == 'InactiveTailCanonicalization' and
         tail['module_count'] == 2 and tail['endpoint_count'] == 19 and
         set(tail['proofs']) == {'InactiveTail','InactiveTailNativeWitness'} and
         tail['reports']['native_witness']['sha256'] == DEPENDENCIES['native_report']['sha256'],
         'Prior tail2/19 remains a separate exact accepted gate')
    for row in tail['proofs'].values():
        need(row['module'] in imports and
             row['source']['sha256'] == imports[row['module']]['source'] and
             row['object']['sha256'] == imports[row['module']]['object'],
             'Prior tail source/object identities differ from actual imports')
    need(native['status'] == 'PASS' and native['module_count'] == native['fresh_kernel_replays'] == 1 and
         native['fresh_endpoint_audits'] == 5 and native['accepted_dependency_modules'] == 66 and
         native['incomplete_modules'] == native['accepted_dependency_compiles'] ==
         native['accepted_dependency_replays'] == 0 and
         len(native['modules']) == 1 and native['protected_file_count'] == 627,
         'Actual separate NativeWitness1/5 report')
    nrow = native['modules'][0]
    need(nrow['module'] == tail['proofs']['InactiveTailNativeWitness']['module'] and
         nrow['source_sha256'] == tail['proofs']['InactiveTailNativeWitness']['source']['sha256'] and
         nrow['object_sha256'] == tail['proofs']['InactiveTailNativeWitness']['object']['sha256'] and
         nrow['official_receipt_sha256'] == tail['proofs']['InactiveTailNativeWitness']['official_receipt']['sha256'],
         'Separate tail gate and actual native-witness receipt agree')
    earlier = dict(native['accepted_module_pins'])
    need(nrow['module'] not in earlier, 'Native target cannot already be its own import')
    earlier[nrow['module']] = {'source':nrow['source_sha256'],'object':nrow['object_sha256']}
    actual = {m:{'source':v['source'],'object':v['object']} for m,v in imports.items()}
    prior_actual = {**earlier,**restored}
    need(len(earlier) == 67 and not set(earlier).intersection(restored) and
         len(prior_actual) == 76 and profile_report['accepted_module_pins'] == prior_actual,
         'Exactly67 existing plus9 restored accepted ProfileWitness imports')
    profile_module = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailProfileWitness'
    need(profile_pin['schema'] == 'p196-inactive-profile-proof-pin-v1' and
         profile_pin['status'] == 'FULL_KERNEL_PASS' and profile_pin['project'] == 'InactiveTailProfileWitness' and
         profile_pin['module_count'] == 1 and profile_pin['endpoint_count'] == 9 and
         set(profile_pin['proofs']) == {'InactiveTailProfileWitness'} and
         profile_pin['reports']['profile_witness']['sha256'] == DEPENDENCIES['profile_report']['sha256'],
         'Prior ProfileWitness1/9 remains a separate exact accepted gate')
    need(profile_report['status'] == 'PASS' and
         profile_report['module_count'] == profile_report['fresh_kernel_replays'] == 1 and
         profile_report['fresh_endpoint_audits'] == 9 and profile_report['accepted_dependency_modules'] == 76 and
         profile_report['incomplete_modules'] == profile_report['accepted_dependency_compiles'] ==
         profile_report['accepted_dependency_replays'] == 0 and
         profile_report['protected_file_count'] == 730 and len(profile_report['modules']) == 1 and
         profile_report['compiler_sha256'] == COMPILER_SHA and
         profile_report['checker_sha256'] == CHECKER_SHA and profile_report['helper_sha256'] == HELPER_SHA and
         profile_report['all_states_reachable_assumption'] is False and
         profile_report['tail_labels_required_reachable'] is False and
         profile_report['invariant_existence_asserted'] is False and profile_report['all_time_196_claim'] is False,
         'Actual separate ProfileWitness1/9 report')
    prow = profile_report['modules'][0]
    pp = profile_pin['proofs']['InactiveTailProfileWitness']
    profile_identity = {'source':prow['source_sha256'],'object':prow['object_sha256']}
    need(prow['module'] == pp['module'] == profile_module and
         profile_identity == {'source':pp['source']['sha256'],'object':pp['object']['sha256']} and
         prow['official_receipt_sha256'] == pp['official_receipt']['sha256'] and
         profile_module not in prior_actual and len(actual) == 77 and
         actual == {**prior_actual, profile_module:profile_identity},
         'Exact prior76 plus accepted ProfileWitness target, without old replay')
    need(profile_report['inherited_valid_pair_letter_language_preservation'] is True and
         profile_report['all_raw_Word_language_equivalence'] is False and
         profile_report['requires_reachable_normal_closed_safe'] is True and
         profile_report['canonical_inactive_tail_preserved'] is True and
         profile_report['native_profile_witness_transport_proved'] is True and
         profile_report['simultaneous_collector_support_proved'] is True and
         profile_report['both_DFA_coordinate_support_proved'] is True and
         profile_report['canonical_raw_safety_support_proved'] is True and
         profile_report['all_45_finish_sources_preserved'] is True and
         profile_report['original_native_closure_rows_preserved'] is True and
         profile_report['original_four_state_global_safety_preserved'] is True and
         profile_report['collector_zero_propagation_claimed'] is False and
         profile_report['concrete_dimacs_map_claimed'] is False and
         profile_report['full_native_cnf_equivalence_claimed'] is False,
         'Supported simultaneous profile, collector and raw-safety witnesses; no concrete-CNF claim')
    for module,identity in earlier.items():
        stem = ORIGINAL_BASE+'/'+module.replace('.','/')
        need(restoration['prior_protected_inputs_before'].get(stem+'.lean') == identity['source'] and
             restoration['prior_protected_inputs_before'].get(stem+'.olean') == identity['object'],
             'Original67 imported expectations were not overwritten during restoration')
    need(incoming['schema'] == 'p196-incoming-profile-proof-pin-v1' and
         incoming['status'] == 'CANONICAL_PASS' and incoming['project'] == 'IncomingProfileClosureNormalization' and
         incoming['module_count'] == 9 and incoming['endpoint_count'] == 62 and
         incoming['full_finish_retention'] == {'original_sources':45,'short_rows':46,'long_rows':205,'long_targets':19} and
         set(incoming['proofs']) == {'IncomingProfileNormalization','IncomingProfileTable',
                                    'IncomingProfileQuotient','IncomingProfileQuotientTable'},
         'Prior incoming9/62 and all45 finish sources remain separately bound')
    profile = {}
    receipts = {}
    for row in incoming['proofs'].values():
        module = row['module']
        need(module not in profile and module in restored, 'Four separate accepted profile modules')
        profile[module] = {'source':row['source']['sha256'],'object':row['object']['sha256']}
        need(profile[module] == restored[module], 'Profile source/object import mismatch')
        receipts[module] = row['official_receipt']['sha256']
    need(len(profile) == 4 and
         restoration['original_local_official_receipts'] ==
         [{'module':module,'sha256':receipts[module]} for module in profile],
         'Original four accepted incoming-profile official receipts')
    sg = incoming['source_union_gate']
    need(sg['status'] == 'CANONICAL_PASS' and sg['project'] == 'NativeClosureFactoring' and
         sg['primary_report']['sha256'] == DEPENDENCIES['factoring_report']['sha256'] and
         factoring['status'] == 'passed' and factoring['errors'] == [] and
         factoring['source_commit'] == sg['source_commit'] == exported['source_commit'] and
         exported['schema'] == 'p196-native-closure-factoring-accepted-objects-v1' and
         exported['report_sha256'] == DEPENDENCIES['factoring_report']['sha256'] and
         len(exported['modules']) == 5, 'Original separately accepted factoring5 report and object export')
    factors, keys = {}, {}
    for row in exported['modules']:
        module = row['module']
        need(module not in factors and module in restored and module not in profile,
             'Five distinct original factoring objects')
        factors[module] = {'source':row['files']['source.lean']['sha256'],
                           'object':row['files']['module.olean']['sha256']}
        keys[module] = row['accepted_key']
        need(factors[module] == restored[module] and
             sg['source_sha256'][module] == factors[module]['source'] and
             factoring['source_modules_sha256'][module] == factors[module]['source'],
             'Factoring source/object/report correspondence')
    need(len(factors) == len(keys) == 5 and set(sg['source_sha256']) == set(factors) and
         keys == restoration['historical_factoring_keys'] and
         {**factors,**profile} == restored, 'Exact factoring5 plus incoming4 restoration partition')
    return {'tail_pin_sha256':DEPENDENCIES['tail_pin']['sha256'],
            'incoming_pin_sha256':DEPENDENCIES['incoming_pin']['sha256'],
            'native_witness_report_sha256':DEPENDENCIES['native_report']['sha256'],
            'factoring_report_sha256':DEPENDENCIES['factoring_report']['sha256'],
            'factoring_export_sha256':DEPENDENCIES['factoring_manifest']['sha256'],
            'existing_imports':67,'restored_imports':9,'profile_witness_imports':1,'accepted_imports':77,
            'profile_witness_report_sha256':DEPENDENCIES['profile_report']['sha256'],
            'profile_witness_pin_sha256':DEPENDENCIES['profile_pin']['sha256'],
            'tail_modules':2,'tail_endpoints':19,'incoming_modules':9,'incoming_endpoints':62,
            'old_proof_replays':0}

def check_gate(root, pin):
    root = Path(root).resolve()
    need(isinstance(pin,dict) and set(pin) == {
        'schema','status','project','module_count','endpoint_count','publication_commits',
        'guard','inventory','restoration','reports','plans','wrappers','reviews','snapshots','runtime','harnesses','proofs','dependencies'},
        'Exact complete one-module four-endpoint proof pin')
    need(pin['schema'] == SCHEMA and pin['status'] == 'FULL_KERNEL_PASS' and
         pin['project'] == PROJECT and type(pin['module_count']) is int and pin['module_count'] == 1 and
         type(pin['endpoint_count']) is int and pin['endpoint_count'] == 4 and
         pin['publication_commits'] == PUBLICATION_COMMITS, 'Accepted1/4 scope and provenance')
    need(pin['guard']['path'] == 'dfa196_search/reverse_profile_gate.py', 'Guard path')
    _raw(root,pin['guard'],digest(Path(__file__).read_bytes()))
    inventory = json.loads(_fixed(root,pin['inventory'],'provenance/reverse_collector_import_inventory.json',INVENTORY_SHA))
    imports = _inventory(inventory)
    restoration = json.loads(_fixed(root,pin['restoration'],
        'provenance/additional_9_imports_restoration.json',RESTORATION_SHA))
    restored = _restoration(restoration,imports)
    dependencies = _inherited(root,pin,imports,restoration,restored)
    for field in ['reports','plans','wrappers','reviews','snapshots','harnesses']:
        need(set(pin[field]) == set(GROUPS), 'The sole separately accepted reverse-collector proof group is required')
    need(set(pin['runtime']) == set(RUNTIME), 'Exact runtime provenance components')
    for name, expected in RUNTIME.items():
        _fixed(root,pin['runtime'][name],expected['relative'],expected['sha256'])
    sdk = _json(root,pin['runtime']['sdk'])
    checker = _json(root,pin['runtime']['checker'])
    need(sdk['status'] == 'PASS_EXACT_SDK_RESTORATION' and sdk['lean_sha256'] == COMPILER_SHA and
         sdk['compile_calls'] == sdk['kernel_replays'] == 0 and
         checker['status'] == 'PASS_EXACT_CHECKER_RESTORATION' and
         checker['checker_sha256'] == CHECKER_SHA and checker['compile_calls'] == checker['kernel_replays'] == 0,
         'Original restored runtime evidence')
    reports, plans, snapshots, recorded = {}, {}, {}, {}
    for name, expected in GROUPS.items():
        prefix = 'groups/'+name+'/'
        report = json.loads(_fixed(root,pin['reports'][name],prefix+'verification.json',expected['report_sha256']))
        plan = json.loads(_fixed(root,pin['plans'][name],prefix+'plan.json',expected['plan_sha256']))
        _fixed(root,pin['wrappers'][name],prefix+'run_first_replay.py',expected['wrapper_sha256'])
        review = json.loads(_fixed(root,pin['reviews'][name],prefix+'independent_replay_review.json',expected['review_sha256']))
        snapshot = json.loads(_fixed(root,pin['snapshots'][name],prefix+'protected_files.json',expected['snapshot_sha256']))
        _fixed(root,pin['harnesses'][name],prefix+'compile_new_module.py.txt',expected['harness_sha256'])
        need(report['status'] == 'PASS' and report['module_count'] == report['fresh_kernel_replays'] == expected['modules'] and
             report['fresh_endpoint_audits'] == expected['endpoints'] and report['incomplete_modules'] == 0 and
             report['accepted_dependency_modules'] == expected['imports'] and
             report['accepted_dependency_compiles'] == report['accepted_dependency_replays'] ==
             report['source_recompiles_during_official_gate'] == report['native_queries'] == 0 and
             report['compiler_sha256'] == COMPILER_SHA and report['checker_sha256'] == CHECKER_SHA and
             report['plan_sha256'] == expected['plan_sha256'] and
             report['wrapper_sha256'] == expected['wrapper_sha256'] and report['helper_sha256'] == HELPER_SHA and
             report['protected_inputs'] == snapshot and len(snapshot) == expected['protected_files'] and
             report['invariant_existence_asserted'] is False and report['all_time_196_claim'] is False,
             'Actual separately accepted verification report')
        need(plan['module_count'] == expected['modules'] and plan['endpoint_count'] == expected['endpoints'] and
             plan['accepted_import_module_count'] == expected['imports'] and plan['source_recompile'] is False and
             plan['accepted_imports_compiled'] == plan['accepted_imports_replayed'] == 0 and
             plan['compiler_sha256'] == COMPILER_SHA and plan['checker_sha256'] == CHECKER_SHA,
             'Original same-object plan')
        need(review['status'] == expected['review_status'] and
             review['plan_sha256'] == expected['plan_sha256'] and
             review['wrapper_sha256'] == expected['wrapper_sha256'] and review['helper_sha256'] == HELPER_SHA,
             'Original independent execution review')
        group_specs = [s for s in SPECS if s['group'] == name]
        need([r['module'] for r in report['modules']] == [s['module'] for s in group_specs],
             'Exact primary report module ordering')
        for row in report['modules']:
            need(row['module'] not in recorded, 'A module cannot be counted twice')
            recorded[row['module']] = row
        reports[name],plans[name],snapshots[name] = report,plan,snapshot
    report = reports['collector_reverse']
    need(report['schema'] == 'p196-profile-collector-reverse-full-verification-v1' and
         report['same_concrete_profile_witness_extended'] is True and
         report['group_reverse_clause_correspondence_proved'] is True and
         report['route_reverse_clause_correspondence_proved'] is True and
         report['canonical_reverse_rows_proved'] is True and
         report['all_45_finish_sources_preserved'] is True and
         report['singleton_aliases_preserved'] is True and
         report['same_Rc_Z_last_raw_witnesses_preserved'] is True and
         report['canonical_inactive_tail_preserved'] is True and
         report['original_native_closure_rows_preserved'] is True and
         report['original_four_state_global_safety_preserved'] is True and
         report['arbitrary_collector_assignment_equivalence_claimed'] is False and
         report['concrete_dimacs_map_claimed'] is False and
         report['full_native_cnf_equivalence_claimed'] is False,
         'Same canonical profile witnesses satisfy both reverse rows; no arbitrary-collector or full-CNF equivalence')
    need(set(pin['proofs']) == {s['short'] for s in SPECS}, 'One exact newly accepted proof module')
    sources = {s['short']:_raw(root,pin['proofs'][s['short']]['source'],s['source'],True) for s in SPECS}
    closures = {s['short']:_closure(s['module'],imports,sources) for s in SPECS}
    summaries = {s['short']:_module(root,s,pin['proofs'][s['short']],recorded[s['module']],
        closures[s['short']],reports[s['group']],plans[s['group']],snapshots[s['group']]) for s in SPECS}
    need([len(closures[s['short']]) for s in SPECS] == [78] and
         len(set().union(*(set(c) for c in closures.values()))) == 78,
         'Exact transitive closure union')
    return {'status':'PASS_BOUND_PROFILE_COLLECTOR_REVERSE','project':PROJECT,'modules':1,'endpoints':4,
        'source_sha256':{s['module']:s['source'] for s in SPECS},
        'object_sha256':{s['module']:s['object'] for s in SPECS},
        'primary_report_sha256':{k:v['report_sha256'] for k,v in GROUPS.items()},
        'proof_group_counts':{'collector_reverse':[1,4]},
        'inventory_sha256':INVENTORY_SHA,'restoration_sha256':RESTORATION_SHA,'logical_module_union':78,
        'official_receipt_sha256':{k:v['official_receipt_sha256'] for k,v in summaries.items()},
        'separate_dependencies':dependencies,
        'support':{'minimum_states':20,'fixed_anchor_labels':20,'letters':19,
            'reachable_cutoff':'20 <= K <= N','first_free_label':20,
            'inactive_transition_target':0,'inactive_final_bits':False,
            'requires_reachable_normal_closed_safe':True,
            'valid_pair_letter_language_preserved':True,'all_raw_Word_language_equivalence':False,
            'original_Closed_Safe_seed_preserved':True,'same_representative_satisfies_old380_prefix_seen':True,
            'Rc_group_z_route_coordinates':'both DFA coordinates < K',
            'finish_coordinate':'DFA coordinate b < K','raw_safety_coordinate':'DFA coordinate < K',
            'simultaneous_collector_support_proved':True,'singleton_Rc_SuZ_aliases_preserved':True,
            'all45_native_finish_sources_retained':True,'collector_zero_propagation_claimed':False,
            'group_reverse_Rc_disjunction_proved':True,'route_reverse_SuZ_disjunction_proved':True,
            'same_concrete_profile_witness_for_forward_and_reverse_rows':True,
            'original_native_closure_rows_preserved':True,'original_four_state_global_safety_preserved':True,
            'concrete_dimacs_map_claimed':False,'full_native_cnf_equivalence_claimed':False,
            'requires_user_reachability_premise':False,'requires_all_states_used':False},
        'inherited_profile_witness_1_9_replaced':False,'inherited_tail_2_19_replaced':False,'inherited_incoming_profile_9_62_replaced':False,
        'inherited_anchored_order_4_16_replaced':False,'inherited_reachable_cutoff_4_10_replaced':False,
        'lean_replayed_here':False,'constructor_queries':0,'whole_repository_verification':False}

def _entries(pin):
    entries = [pin['guard'],pin['inventory'],pin['restoration'],*pin['dependencies'].values()]
    for field in ['reports','plans','wrappers','reviews','snapshots','harnesses']:
        entries.extend(pin[field].values())
    entries.extend(pin['runtime'].values())
    for spec in SPECS:
        entries.extend(pin['proofs'][spec['short']][key] for key in PROOF_FIELDS)
    result = {}
    for entry in entries:
        path = entry['path']
        need(path not in result or result[path] == entry,'Conflicting exact copied proof path')
        result[path] = entry
    need(len(result) == 29,'Complete copied proof evidence set')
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
