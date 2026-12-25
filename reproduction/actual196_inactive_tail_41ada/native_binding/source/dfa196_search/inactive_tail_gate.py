"""Bind actual InactiveTail1/14 and NativeWitness1/5 acceptance for the P196 native constructor.
This reads original proof evidence only; it never invokes Lean, a solver, or a checker.
The original incoming9/62, anchored4/16 and reachable4/10 gates remain separate.
"""
from pathlib import Path, PurePosixPath
import hashlib, json, os, re

SCHEMA = 'p196-inactive-tail-proof-pin-v1'
PROJECT = 'InactiveTailCanonicalization'
PROOF_DIRECTORY = 'dfa196_search/inactive_tail_proof'
PIN_FILE = 'inactive_tail_gate_pin.json'
IDENTITY_FILE = 'inactive_tail_gate_identity.json'
EMPTY_SHA = 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
MEMORY_LIMIT = 8589934592
ORIGINAL_BASE = '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean'
ORIGINAL_TOOLCHAIN = '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux'
ORIGINAL_CHECKER = '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
INVENTORY_SHA = '6c45eda39bb4aff9b2514d1e19a05943a871f2b0c5e560ad3902ad43f1ed8d58'
RESTORATION_SHA = '4237c852bb3d982af77f886a47f90e2a032c071eb4141998a90fde467593f79b'
PUBLICATION_COMMITS = {'inactive_tail': 'f958ccf6df3b88c0745b9870e848ac5781e13fd9', 'native_witness': 'b9309a7670bb1a5de2755fa3e995d62b6c9dfa93'}
PROOF_FIELDS = ['source', 'object', 'compile_receipt', 'compile_log', 'source_snapshot', 'invocation_receipt', 'official_receipt', 'replay_log', 'audit_source', 'audit_log']
SPECS = [{'short': 'InactiveTail', 'module': 'P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTail', 'group': 'inactive_tail', 'source': 'd28fa13e51b0ff56b4cf61d80738b2127c4ac2ac69636e8b6c0eec98357d3eb8', 'object': '0ada9f4b283c06bd0e7a469463487b87177139985141590ee27931af49281e21', 'object_bytes': 364584, 'endpoints': ['Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.reset_tail_canonical', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.run_reset_tail_valid', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.accepts_reset_tail_valid', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.admissible_foldPrefix_letters', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.accepts_reset_tail_foldPrefix', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.closed_reset_tail_iff', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.safe_reset_tail_iff', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.native_labels_reset_tail', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.reachable_normal_reset_tail', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.prefixSeen_reset_tail', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.exists_original_inactive_tail_normal_form', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.inactive_tail_native_existence_iff', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.inactive_tail_transition_clause', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.inactive_tail_final_clause'], 'harness': '5e4948900b2e224e8fc5375df084bbb4ec92d8b064a49466d4ca6891adba7a36', 'compile_command': ['/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean', '-j1', '-s262144', '-DwarningAsError=true', '-o', '/workspace/scratch/41adaf5a294f/inactive_tail_canonicalization/compile_staging/inactive_tail/attempt_0003/module.olean', '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/InactiveTail.lean'], 'closure_modules': 51, 'file_sha256': {'source': 'd28fa13e51b0ff56b4cf61d80738b2127c4ac2ac69636e8b6c0eec98357d3eb8', 'object': '0ada9f4b283c06bd0e7a469463487b87177139985141590ee27931af49281e21', 'compile_receipt': 'c1dfdf8ceac400f35a6997131e76463b677de4ed535d1ab5dae6c023a5bd6cae', 'compile_log': '31557c0aa04b77b0d776dbcdc1cf684c5a0e6af3397fcd7384b3019683092f7a', 'source_snapshot': 'd28fa13e51b0ff56b4cf61d80738b2127c4ac2ac69636e8b6c0eec98357d3eb8', 'invocation_receipt': '3f13f5c3733e21366e58aad391d7b7da552f6716c7b29687c7ba98200ecaaa83', 'official_receipt': '63b22b8d70c5f5263fadb6a676d9f35206c534ec936d943925125c6511f4d6de', 'replay_log': '7a5adccb9aeb6093aabf2b12ca5fdfac90ebe00a3c398ff964dcb61c29e5c8c6', 'audit_source': '40653e58a75da5601895378335bddf8cac9e8d2fa02661897c1ec6b06f6b8e67', 'audit_log': '31557c0aa04b77b0d776dbcdc1cf684c5a0e6af3397fcd7384b3019683092f7a'}}, {'short': 'InactiveTailNativeWitness', 'module': 'P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailNativeWitness', 'group': 'native_witness', 'source': '3d2447bb95fd316db1e4bdd01a02512e18b99da4c666b709842a73d104b65dde', 'object': 'fe848767afc6bf93ae7baefa74ab73c9c8ed2e0ab828a4938802c64a5810c3a2', 'object_bytes': 433608, 'endpoints': ['Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.NativeWitness.native_rows_reset_tail', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.NativeWitness.safety_rows_reset_tail', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.NativeWitness.restricted_witnesses_active', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.NativeWitness.restricted_witnesses_inactive', 'Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.NativeWitness.native_auxiliary_witness_reset_tail'], 'harness': 'a19e3b92148a794d0f33b30fb7b584235326a82a471b35a167b29ecd1c670c42', 'compile_command': ['/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean', '-j1', '-s262144', '-DwarningAsError=true', '-o', '/workspace/scratch/41adaf5a294f/inactive_tail_canonicalization/native_witness/compile_staging/native_witness/attempt_0002/module.olean', '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/InactiveTailNativeWitness.lean'], 'closure_modules': 67, 'file_sha256': {'source': '3d2447bb95fd316db1e4bdd01a02512e18b99da4c666b709842a73d104b65dde', 'object': 'fe848767afc6bf93ae7baefa74ab73c9c8ed2e0ab828a4938802c64a5810c3a2', 'compile_receipt': '791c3ef0eda539f191f55f908aa8e24efffe5cf53f995a2566765acc06b5edc3', 'compile_log': 'ab213cb07263c65e9ae07a7464befc4b11d7778c5fccba52aae21c3c0884235e', 'source_snapshot': '3d2447bb95fd316db1e4bdd01a02512e18b99da4c666b709842a73d104b65dde', 'invocation_receipt': '3e200edc0a210d55b084546efc3fea97b7bbc340d71a6629d606b55c186b58b3', 'official_receipt': 'dfc646156b2af2b6f26a24fd4c62ea3340251ccc10c721ae264f392a0e1376d0', 'replay_log': '6bf5d90cd119a3da6f4671805f54767852ba50b17352408b3d6c94d00c982683', 'audit_source': 'be940af6c7e9d8c3ac65ea2cef5608ab4f876607cdc79dba706e047b683b2ba3', 'audit_log': 'ab213cb07263c65e9ae07a7464befc4b11d7778c5fccba52aae21c3c0884235e'}}]
GROUPS = {'inactive_tail': {'modules': 1, 'endpoints': 14, 'imports': 50, 'protected_files': 482, 'report_sha256': 'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0', 'plan_sha256': 'bb98e320d5ffc222946f7095680b7e53605b0449f4ce1025c6e7859b440ef0e4', 'wrapper_sha256': '8e4b2364de3654597789792b6b2d65e7f0338114ef7a72c6112512f0f49160fa', 'review_sha256': 'cb90c244a1402864c1d56861ffaa6066923f236c8397fef1966981ac965425a4', 'review_status': 'PASS_INACTIVE_TAIL_FIRST_REPLAY_SOURCE_REVIEW', 'snapshot_sha256': 'd80cea670f1154e8cf3f8f6ebace82b2d229c88c3d0721966e2f79b3e2b49c2a', 'harness_sha256': '5e4948900b2e224e8fc5375df084bbb4ec92d8b064a49466d4ca6891adba7a36'}, 'native_witness': {'modules': 1, 'endpoints': 5, 'imports': 66, 'protected_files': 627, 'report_sha256': '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38', 'plan_sha256': '58f159c4103d66706d506bd76bafefeb96ee285b1373d7e26b5fbeebf5f4b05a', 'wrapper_sha256': 'df3f3cd557496c8efde5638d4cebf864e96bdcf4234d00fc172e287c649a1c71', 'review_sha256': '95b6c2ea3a358a3051f79cac3c83cf624e0ee9b9a79084abc88b87c2e67ab937', 'review_status': 'PASS_INACTIVE_TAIL_NATIVE_WITNESS_FIRST_REPLAY_SOURCE_REVIEW', 'snapshot_sha256': '660d9a56d320cc6e2f35df88e644b279ad8b58ae583fdf9a1e5a05329152a2a9', 'harness_sha256': 'a19e3b92148a794d0f33b30fb7b584235326a82a471b35a167b29ecd1c670c42'}}
RUNTIME = {'sdk': {'relative': 'provenance/sdk_restore_receipt.json', 'sha256': 'a7e560076300c0803cc22748ed4105aae67172c24ef1b8a2f01eb22522d9236d'}, 'checker': {'relative': 'provenance/checker_restore_receipt.json', 'sha256': 'd38d0b1ec22b61f4a7f047a670c9209e65f622e0d28f05eb49f475280947e0f1'}, 'official_helper': {'relative': 'provenance/replay_owned_module.py.txt', 'sha256': '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'}}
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
    need(data['schema'] == 'p196-inactive-native-frozen-import-inventory-v1' and
         data['status'] == 'EXACT_ACCEPTED_SOURCE_OBJECT_IMPORTS' and
         data['complete_closure_count'] == 67 and data['dependency_count'] == 66 and
         data['new_module'] == SPECS[1]['module'] and
         data['old_compiles'] == data['old_replays'] == 0 and
         data['accepted_inactive_tail_report_sha256'] == GROUPS['inactive_tail']['report_sha256'] and
         data['restoration_sha256'] == RESTORATION_SHA,
         'Exact source-bound66-import NativeWitness inventory required')
    specs = {s['module']:s for s in SPECS}
    result, seen = {}, set()
    for row in data['modules']:
        module = row['module']
        need(module not in seen and module.startswith('P196.'), 'Duplicate or foreign module')
        seen.add(module)
        need(all(name.startswith('P196.') or name in ('Lean','Std') for name in row['imports']),
             'Original P196 or fixed SDK imports')
        stem = ORIGINAL_BASE + '/' + module.replace('.', '/')
        need(row['source_path'] == stem+'.lean' and row['object_path'] == stem+'.olean' and
             type(row['source_bytes']) is int and row['source_bytes'] > 0 and
             type(row['object_bytes']) is int and row['object_bytes'] >= 64,
             'Original imported source/object paths and sizes')
        if module in specs:
            need(module == SPECS[0]['module'] and row['source_sha256'] == specs[module]['source'] and
                 row['object_sha256'] == specs[module]['object'], 'Accepted InactiveTail inventory mismatch')
        else:
            need(re.fullmatch(r'[0-9a-f]{64}', row['source_sha256']) and
                 re.fullmatch(r'[0-9a-f]{64}', row['object_sha256']), 'Imported source/object pins')
            result[module] = {'source':row['source_sha256'],'object':row['object_sha256'],
                              'imports':[name for name in row['imports'] if name.startswith('P196.')]}
    need(len(seen) == 66 and len(result) == 65 and SPECS[0]['module'] in seen and
         SPECS[1]['module'] not in seen, 'Exactly65 earlier imports plus accepted InactiveTail')
    return result

def _restoration(data, imports):
    need(data['schema'] == 'p196-inactive-native-exact-import-restoration-v1' and
         data['status'] == 'PASS_EXACT_SOURCE_OBJECT_RESTORATION' and
         data['module_count'] == 15 and len(data['modules']) == len(set(data['modules'])) == 15 and
         len(data['protected_files']) == 30 and
         data['source_compilations'] == data['official_replays'] == data['accepted_proof_replays'] ==
         data['ledger_writes'] == data['solver_queries'] == 0 and
         data['historical_traces_or_acceptance_keys_reassigned'] is False and
         data['prior_protected_inputs_unchanged'] is True and
         data['prior_protected_inputs_before'] == data['prior_protected_inputs_after'],
         'Original additional15-import restoration; no new acceptance or old replay')
    need(data['archive']['sha256'] == '65b9c0f2f9bc5cd53844e8cdccab90b62ddf778013805fa5055e98824d8f3949' and
         data['archive']['bytes'] == 107088734 and data['archive']['crc'] == 'PASS' and
         data['archive']['library_file_id'] == 'libfile_478b5f467d9c8191a799fa860c00d0e5' and
         data['bundle_sha256'] == '9888504514086269e9bc9acd783583e9390dde1856f9e4f04b0d5b909689c956',
         'Exact durable common import bundle')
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
    need(all(set(row) == {'source','object'} for row in restored.values()), 'Complete15 restored pairs')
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

def check_gate(root, pin):
    root = Path(root).resolve()
    need(isinstance(pin,dict) and set(pin) == {
        'schema','status','project','module_count','endpoint_count','publication_commits',
        'guard','inventory','restoration','reports','plans','wrappers','reviews','snapshots','runtime','harnesses','proofs'},
        'Exact complete two-module nineteen-endpoint proof pin')
    need(pin['schema'] == SCHEMA and pin['status'] == 'FULL_KERNEL_PASS' and
         pin['project'] == PROJECT and type(pin['module_count']) is int and pin['module_count'] == 2 and
         type(pin['endpoint_count']) is int and pin['endpoint_count'] == 19 and
         pin['publication_commits'] == PUBLICATION_COMMITS, 'Accepted2/19 scope and provenance')
    need(pin['guard']['path'] == 'dfa196_search/inactive_tail_gate.py', 'Guard path')
    _raw(root,pin['guard'],digest(Path(__file__).read_bytes()))
    inventory = json.loads(_fixed(root,pin['inventory'],'provenance/native_witness_import_inventory.json',INVENTORY_SHA))
    imports = _inventory(inventory)
    restored = _restoration(json.loads(_fixed(root,pin['restoration'],
        'provenance/additional_15_imports_restoration.json',RESTORATION_SHA)),imports)
    for field in ['reports','plans','wrappers','reviews','snapshots','harnesses']:
        need(set(pin[field]) == set(GROUPS), 'Both separately accepted proof groups required')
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
             report['all_states_reachable_assumption'] is False and
             report['tail_labels_required_reachable'] is False and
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
    need(reports['inactive_tail']['valid_pair_letter_language_preserved'] is True and
         reports['inactive_tail']['all_raw_Word_language_equivalence'] is False and
         reports['inactive_tail']['joint_reachable_and_anchor_prefix_normal_form'] is True and
         reports['inactive_tail']['native_existing_witness_transport_proved'] is False and
         reports['native_witness']['native_existing_witness_transport_proved'] is True and
         reports['native_witness']['requires_reachable_normal_and_existing_native_witnesses'] is True and
         reports['native_witness']['original_native_closure_rows_preserved'] is True and
         reports['native_witness']['original_four_state_global_safety_preserved'] is True and
         reports['native_witness']['active_Rc_X_safety_entries_unchanged'] is True and
         reports['native_witness']['inactive_Rc_X_safety_entries_false'] is True and
         reports['native_witness']['concrete_dimacs_map_claimed'] is False and
         all(report['full_native_cnf_equivalence_claimed'] is False for report in reports.values()),
         'Distinct original semantic and existing native-witness transport scopes')
    earlier = dict(reports['inactive_tail']['accepted_module_pins'])
    earlier[SPECS[0]['module']] = {'source':SPECS[0]['source'],'object':SPECS[0]['object']}
    need(not set(earlier).intersection(restored) and
         reports['native_witness']['accepted_module_pins'] == {**earlier,**restored} and
         len(earlier) == 51, 'Exact51 accepted plus15 restored imported identity union')
    need(set(pin['proofs']) == {s['short'] for s in SPECS}, 'Two exact newly accepted proof modules')
    sources = {s['short']:_raw(root,pin['proofs'][s['short']]['source'],s['source'],True) for s in SPECS}
    closures = {s['short']:_closure(s['module'],imports,sources) for s in SPECS}
    summaries = {s['short']:_module(root,s,pin['proofs'][s['short']],recorded[s['module']],
        closures[s['short']],reports[s['group']],plans[s['group']],snapshots[s['group']]) for s in SPECS}
    need([len(closures[s['short']]) for s in SPECS] == [51,67] and
         len(set().union(*(set(c) for c in closures.values()))) == 67,
         'Exact transitive closure union')
    return {'status':'PASS_BOUND_INACTIVE_TAIL_NORMALIZATION','project':PROJECT,'modules':2,'endpoints':19,
        'source_sha256':{s['module']:s['source'] for s in SPECS},
        'object_sha256':{s['module']:s['object'] for s in SPECS},
        'primary_report_sha256':{k:v['report_sha256'] for k,v in GROUPS.items()},
        'proof_group_counts':{'inactive_tail':[1,14],'native_witness':[1,5]},
        'inventory_sha256':INVENTORY_SHA,'restoration_sha256':RESTORATION_SHA,'logical_module_union':67,
        'official_receipt_sha256':{k:v['official_receipt_sha256'] for k,v in summaries.items()},
        'normalization':{'minimum_states':20,'fixed_anchor_labels':20,'letters':19,
            'reachable_cutoff':'20 <= K <= N','ordered_positions':'19*K','first_free_label':20,
            'inactive_transition_target':0,'inactive_final_bits':False,
            'valid_pair_letter_language_preserved':True,'all_raw_Word_language_equivalence':False,
            'original_Closed_Safe_seed_preserved':True,'same_representative_satisfies_old380_prefix_seen':True,
            'active_Rc_X_coordinates':'both DFA coordinates < K',
            'active_safety_coordinates':'DFA coordinate < K','inactive_Rc_X_safety_entries_false':True,
            'original_native_closure_rows_preserved':True,'original_four_state_global_safety_preserved':True,
            'all45_native_finish_sources_retained':True,'concrete_dimacs_map_claimed':False,
            'requires_user_reachability_premise':False,'requires_all_states_used':False},
        'inherited_incoming_profile_9_62_replaced':False,'inherited_anchored_order_4_16_replaced':False,
        'inherited_reachable_cutoff_4_10_replaced':False,
        'lean_replayed_here':False,'constructor_queries':0,'whole_repository_verification':False}

def _entries(pin):
    entries = [pin['guard'],pin['inventory'],pin['restoration']]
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
    need(len(result) == 38,'Complete copied proof evidence set')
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
