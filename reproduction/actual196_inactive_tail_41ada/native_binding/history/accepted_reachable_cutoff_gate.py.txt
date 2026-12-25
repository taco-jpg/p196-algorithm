"""Bind actual reachable3/7 and bridge1/3 acceptance for the P196 native constructor.
This reads original proof evidence only; it never invokes Lean, a solver, or a checker.
The original incoming9/62 and anchored4/16 gates remain separate.
"""
from pathlib import Path, PurePosixPath
import hashlib, json, os, re

SCHEMA = 'p196-reachable-cutoff-proof-pin-v1'
PROJECT = 'AnchoredReachableOrder'
PROOF_DIRECTORY = 'dfa196_search/reachable_cutoff_proof'
PIN_FILE = 'reachable_cutoff_gate_pin.json'
IDENTITY_FILE = 'reachable_cutoff_gate_identity.json'
EMPTY_SHA = 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'
COMPILER_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER_SHA = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
MEMORY_LIMIT = 8589934592
ORIGINAL_BASE = '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean'
ORIGINAL_TOOLCHAIN = '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux'
ORIGINAL_CHECKER = '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker'
INVENTORY_SHA = 'abb55fbfb3cbee9b70e66c3e5e43c4cdaf7e6166679d2ad679cca2ae18d2d663'
PUBLICATION_COMMITS = {'reachable': 'b874fc3839aa8cf87af7792b136490ff20ef1b5c', 'bridge': '3d0c942058d72f63f4e4ec953c6f48ed68e12ea4'}
PROOF_FIELDS = ['source', 'object', 'compile_receipt', 'compile_log', 'source_snapshot', 'invocation_receipt', 'official_receipt', 'replay_log', 'audit_source', 'audit_log']
SPECS = [{'short': 'AnchorsReachable', 'module': 'P196.FoldedDFAMonitor.AnchoredReachableOrder.AnchorsReachable', 'group': 'reachable', 'source': '23adacf808fa78efc0167e0b8838a06ce69481929bbb39f71c5bf9a74d2a67f8', 'object': '8dee48d3fa659ca6403e3a36273318544e7706fffba58dc658c506839f61e566', 'object_bytes': 135664, 'endpoints': ['Agent104.DFASafety.AnchoredReachableOrder.anchor_prefix_letters', 'Agent104.DFASafety.AnchoredReachableOrder.native_anchor_labels_reachable'], 'harness': '3245f0bbc3c69a5fd08e25af465a21a3cba88224977ac051736bb90fd84ee28d', 'compile_command': ['/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean', '-j1', '-s65536', '-DwarningAsError=true', '-o', '/workspace/scratch/41adaf5a294f/anchored_reachable_normalization/compile_staging/anchors_reachable/attempt_0001/module.olean', '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/AnchorsReachable.lean'], 'closure_modules': 43, 'file_sha256': {'source': '23adacf808fa78efc0167e0b8838a06ce69481929bbb39f71c5bf9a74d2a67f8', 'object': '8dee48d3fa659ca6403e3a36273318544e7706fffba58dc658c506839f61e566', 'compile_receipt': 'c446072e4d932e8ef2c36e0e062d992d9a668b7508b8bd28ae68a1f43d03f0fa', 'compile_log': '67840b28ea12de84d0a9c4490ca92f69de6ebba4c5407091e48616f2203cb00e', 'source_snapshot': '23adacf808fa78efc0167e0b8838a06ce69481929bbb39f71c5bf9a74d2a67f8', 'invocation_receipt': 'b8a4e0d50ebf5440a2fbf0faa4e26bf1445ef77ba010cac592491f264b806429', 'official_receipt': 'd01d9a2c631c5a2c3662b8a38a074c30a54545dc9ed5785630c259d24be5d02e', 'replay_log': 'b7c1cf3d93b1965ad0156896db6ad20afdf01c23c75ba534766ac2ffd0ae9573', 'audit_source': '81a542f744a9d04ba05b8938c0fbe62b10df81ca64a72c2b3943d7a8c161232d', 'audit_log': '67840b28ea12de84d0a9c4490ca92f69de6ebba4c5407091e48616f2203cb00e'}}, {'short': 'Construction', 'module': 'P196.FoldedDFAMonitor.AnchoredReachableOrder.Construction', 'group': 'reachable', 'source': '018523f4210c9839894146ca4635d9abd2227043f9adcff1f40a2ce006c01847', 'object': 'a7c1f30b26357f06430d7467caa454ae277d24e6b05e327ef7b35b3c115f9604', 'object_bytes': 931472, 'endpoints': ['Agent104.DFASafety.AnchoredReachableOrder.exists_reachable_order_permutation'], 'harness': '3245f0bbc3c69a5fd08e25af465a21a3cba88224977ac051736bb90fd84ee28d', 'compile_command': ['/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean', '-j1', '-s65536', '-DwarningAsError=true', '-o', '/workspace/scratch/41adaf5a294f/anchored_reachable_normalization/compile_staging/construction/attempt_0003/module.olean', '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/Construction.lean'], 'closure_modules': 46, 'file_sha256': {'source': '018523f4210c9839894146ca4635d9abd2227043f9adcff1f40a2ce006c01847', 'object': 'a7c1f30b26357f06430d7467caa454ae277d24e6b05e327ef7b35b3c115f9604', 'compile_receipt': '05cc037e7c4f3f894eda435d76b5af85f042e456e024c0e914e9692f8768ae8c', 'compile_log': '35023ce8ccae9591eaacb92d5d08353df00909abce5d64255549dcd65da44f65', 'source_snapshot': '018523f4210c9839894146ca4635d9abd2227043f9adcff1f40a2ce006c01847', 'invocation_receipt': 'fa532c9ef5b15f124181742f18912003e6fd3060508b35ca94041edc2f7ec197', 'official_receipt': 'af13f24a4e769e6c6ae819d6562c8ad8d29de9f9df2591019910692ba28f17bc', 'replay_log': 'f7f78d71b65ef4f405b4e82222c5eb4bf94c7bbddae9a189cfe98e124f7fbf77', 'audit_source': 'a369cc80567ddbb7ef287e317ae9159665fd008eb4151c6d727badb75971239e', 'audit_log': '35023ce8ccae9591eaacb92d5d08353df00909abce5d64255549dcd65da44f65'}}, {'short': 'OriginalInvariant', 'module': 'P196.FoldedDFAMonitor.AnchoredReachableOrder.OriginalInvariant', 'group': 'reachable', 'source': '416bfe4b0a5ba542cf1288ea33a9646a7d0d05e951e131c2cab751a08caab692', 'object': '70df269ce6731f1fae173b0db08e3e3f16b2cf19184fe9f9fef74459f19a0a94', 'object_bytes': 413160, 'endpoints': ['Agent104.DFASafety.AnchoredReachableOrder.exists_pinned_reachable_order', 'Agent104.DFASafety.AnchoredReachableOrder.exists_original_reachable_normal_form', 'Agent104.DFASafety.AnchoredReachableOrder.reachable_native_existence_iff', 'Agent104.DFASafety.AnchoredReachableOrder.reachable_predecessor_clause'], 'harness': '3245f0bbc3c69a5fd08e25af465a21a3cba88224977ac051736bb90fd84ee28d', 'compile_command': ['/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean', '-j1', '-s65536', '-DwarningAsError=true', '-o', '/workspace/scratch/41adaf5a294f/anchored_reachable_normalization/compile_staging/original_invariant/attempt_0002/module.olean', '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/OriginalInvariant.lean'], 'closure_modules': 48, 'file_sha256': {'source': '416bfe4b0a5ba542cf1288ea33a9646a7d0d05e951e131c2cab751a08caab692', 'object': '70df269ce6731f1fae173b0db08e3e3f16b2cf19184fe9f9fef74459f19a0a94', 'compile_receipt': '167649a18fc304b7783fa91b10bb2cf2f3829fa6d8b64052d61d652f6a4deac2', 'compile_log': 'c8fd08e4fc84125650854329b1e0f543c485a62c530177902ef7a9a473c5cd52', 'source_snapshot': '416bfe4b0a5ba542cf1288ea33a9646a7d0d05e951e131c2cab751a08caab692', 'invocation_receipt': '9c23a94ab4d1246e844abd92dbe864387fd5002d708fcbff69111695a3dbb157', 'official_receipt': '557e0cf0b590e69b474987a4b27bf7c36b123ae178c02476d6cc7efd7eda92d3', 'replay_log': '8b3fee23a12b13ea76941d73e651a6aa1a0712887c6a7cf5a442e8be37c1a7a9', 'audit_source': 'b109cab4b8356f5aa440f8968027a85e394dfa2fecc6d3cfd1ec457127e7d868', 'audit_log': 'c8fd08e4fc84125650854329b1e0f543c485a62c530177902ef7a9a473c5cd52'}}, {'short': 'AnchorPrefixBridge', 'module': 'P196.FoldedDFAMonitor.AnchoredReachableOrder.AnchorPrefixBridge', 'group': 'bridge', 'source': 'd7cd6f85bc621471f1f7992b6cac47c3005ac666b81d020a634e059044a9dcbe', 'object': '2c39c1043e9baa93d6e4d761806f328758901abe051a583a6c49724477fcb468', 'object_bytes': 84704, 'endpoints': ['Agent104.DFASafety.AnchoredReachableOrder.reachable_order_implies_anchor_order', 'Agent104.DFASafety.AnchoredReachableOrder.reachable_order_has_prefixSeen', 'Agent104.DFASafety.AnchoredReachableOrder.exists_joint_reachable_prefixSeen_normal_form'], 'harness': 'deae7c273910eb92635b7d29640c42055b4fc3eede7a03f1ed5be7f0f8fc4647', 'compile_command': ['/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean', '-j1', '-s65536', '-DwarningAsError=true', '-o', '/workspace/scratch/41adaf5a294f/anchored_reachable_constructor/compile_staging/anchor_prefix_bridge/attempt_0002/module.olean', '/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/P196/FoldedDFAMonitor/AnchoredReachableOrder/AnchorPrefixBridge.lean'], 'closure_modules': 50, 'file_sha256': {'source': 'd7cd6f85bc621471f1f7992b6cac47c3005ac666b81d020a634e059044a9dcbe', 'object': '2c39c1043e9baa93d6e4d761806f328758901abe051a583a6c49724477fcb468', 'compile_receipt': '781231aad980c4dc3ce4fc316dd2ff4b678ef0d2f802faec49a5f9cc5596e3fa', 'compile_log': 'c326d9a3416ea0d8fd170d71166c692c817a59f31119b757e70e5b0967930cca', 'source_snapshot': 'd7cd6f85bc621471f1f7992b6cac47c3005ac666b81d020a634e059044a9dcbe', 'invocation_receipt': '31593e57549b17a04db49c38437f92c411854a1466701eb211432831172bb284', 'official_receipt': '019370c9d7a8ee2cd9b91a7820bc290ba99e2e2fb39a4ebf5e8011fa17674554', 'replay_log': 'e1c3b56353a4fd306b8d97d71fffeea8c275fb82e41d7ac6d641e36628cd24b8', 'audit_source': '6e14a59c32a2dbcaa625028d226e02f51743fa383642e3843083743f37618127', 'audit_log': 'c326d9a3416ea0d8fd170d71166c692c817a59f31119b757e70e5b0967930cca'}}]
GROUPS = {'reachable': {'modules': 3, 'endpoints': 7, 'imports': 45, 'protected_files': 250, 'report_sha256': '41c701cce7dc878dba934359d9293081e731de22b985a9150b3446135eb2212a', 'plan_sha256': '68169e62241ba9cf60cc5c4b8c5ea491a98785d6248656c650da2d96308c9011', 'wrapper_sha256': '4c6f0d37bf464b66513a2395eac9d4ac283a276b8c5d119c20bcf2a9aec24263', 'review_sha256': '9ac53de2ef24c421ca1a71ca632a33fac21d9b4f614735355f6ff78c00bfa7b1', 'review_status': 'PASS_THREE_MODULE_FIRST_REPLAY_SOURCE_REVIEW', 'snapshot_sha256': '7d5dd513817954e9fb2cdf07a657ffcd4438a9e8bfb552b99f24aaca5b6bbb89', 'harness_sha256': '3245f0bbc3c69a5fd08e25af465a21a3cba88224977ac051736bb90fd84ee28d'}, 'bridge': {'modules': 1, 'endpoints': 3, 'imports': 49, 'protected_files': 321, 'report_sha256': 'a7b9167590a9506ccf8d00cdaaacf8cdfe3f772383b870c7a1ab381007866713', 'plan_sha256': 'efb5fbb16ba79725bc7705d04f0e6b7146d59f29f399d881828b1c51be01a383', 'wrapper_sha256': '49801077c920ade82ee041c6d37bdb18a2827097c33e410fb60ea1271298a847', 'review_sha256': '45453049db32d9d421a90f2ba311e0ce124439b23b88b9f593793ccd30ad397b', 'review_status': 'PASS_ANCHOR_PREFIX_BRIDGE_FIRST_REPLAY_SOURCE_REVIEW', 'snapshot_sha256': '39b7078d351ab4e260d5dddf2a6b491e6a3edbcd8ca19532aba9cc49ad24eee9', 'harness_sha256': 'deae7c273910eb92635b7d29640c42055b4fc3eede7a03f1ed5be7f0f8fc4647'}}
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
    need(data['schema'] == 'p196-anchor-prefix-bridge-import-source-inventory-v1' and
         data['logical_modules'] == 50 and data['existing_modules'] == 49 and data['new_modules'] == 1 and
         data['Lean_calls'] == data['old_builds'] == data['old_replays'] == 0,
         'Exact source-bound50-module inventory required')
    specs = {s['module']:s for s in SPECS}
    result, seen = {}, set()
    for row in data['modules']:
        module = row['module']
        need(module not in seen and module.startswith('P196.'), 'Duplicate or foreign module')
        seen.add(module)
        need(all(name.startswith('P196.') for name in row['imports']), 'Original P196 import names')
        if module in specs:
            need(row['source_sha256'] == specs[module]['source'], 'New source inventory mismatch')
            if 'object_sha256' in row:
                need(row['object_sha256'] == specs[module]['object'], 'Accepted new object mismatch')
        else:
            need(re.fullmatch(r'[0-9a-f]{64}', row['source_sha256']) and
                 re.fullmatch(r'[0-9a-f]{64}', row['object_sha256']), 'Imported source/object pins')
            result[module] = {'source':row['source_sha256'],'object':row['object_sha256'],
                              'imports':row['imports']}
    need(len(seen) == 50 and len(result) == 46 and set(specs) <= seen,
         'Exactly46 earlier imports and four newly accepted modules')
    return result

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
    return {'source_sha256':spec['source'],'object_sha256':spec['object'],
            'compile_receipt_sha256':proof['compile_receipt']['sha256'],
            'official_receipt_sha256':proof['official_receipt']['sha256'],
            'invocation_receipt_sha256':proof['invocation_receipt']['sha256'],
            'endpoints':spec['endpoints'],'observed_axioms':axioms,'closure_modules':len(closure)}

def check_gate(root, pin):
    root = Path(root).resolve()
    need(isinstance(pin,dict) and set(pin) == {
        'schema','status','project','module_count','endpoint_count','publication_commits',
        'guard','inventory','reports','plans','wrappers','reviews','snapshots','runtime','harnesses','proofs'},
        'Exact complete four-module ten-endpoint proof pin')
    need(pin['schema'] == SCHEMA and pin['status'] == 'FULL_KERNEL_PASS' and
         pin['project'] == PROJECT and type(pin['module_count']) is int and pin['module_count'] == 4 and
         type(pin['endpoint_count']) is int and pin['endpoint_count'] == 10 and
         pin['publication_commits'] == PUBLICATION_COMMITS, 'Accepted4/10 scope and provenance')
    need(pin['guard']['path'] == 'dfa196_search/reachable_cutoff_gate.py', 'Guard path')
    _raw(root,pin['guard'],digest(Path(__file__).read_bytes()))
    inventory = json.loads(_fixed(root,pin['inventory'],'provenance/bridge_import_inventory.json',INVENTORY_SHA))
    imports = _inventory(inventory)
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
    need(set(pin['proofs']) == {s['short'] for s in SPECS}, 'Four exact newly accepted proof modules')
    sources = {s['short']:_raw(root,pin['proofs'][s['short']]['source'],s['source'],True) for s in SPECS}
    closures = {s['short']:_closure(s['module'],imports,sources) for s in SPECS}
    summaries = {s['short']:_module(root,s,pin['proofs'][s['short']],recorded[s['module']],
        closures[s['short']],reports[s['group']],plans[s['group']],snapshots[s['group']]) for s in SPECS}
    need([len(closures[s['short']]) for s in SPECS] == [43,46,48,50] and
         len(set().union(*(set(c) for c in closures.values()))) == 50,
         'Exact transitive closure union')
    return {'status':'PASS_BOUND_REACHABLE_CUTOFF_NORMALIZATION','project':PROJECT,'modules':4,'endpoints':10,
        'source_sha256':{s['module']:s['source'] for s in SPECS},
        'object_sha256':{s['module']:s['object'] for s in SPECS},
        'primary_report_sha256':{k:v['report_sha256'] for k,v in GROUPS.items()},
        'proof_group_counts':{'reachable':[3,7],'bridge':[1,3]},
        'inventory_sha256':INVENTORY_SHA,'logical_module_union':50,
        'official_receipt_sha256':{k:v['official_receipt_sha256'] for k,v in summaries.items()},
        'normalization':{'minimum_states':20,'fixed_anchor_labels':20,'letters':19,
            'reachable_cutoff':'20 <= K <= N','ordered_positions':'19*K','first_free_label':20,
            'untouched_tail_labels':True,'full_word_language_preserved':True,
            'original_Closed_Safe_seed_preserved':True,'same_representative_satisfies_old380_prefix_seen':True,
            'requires_user_reachability_premise':False,'requires_all_states_used':False},
        'inherited_incoming_profile_9_62_replaced':False,'inherited_anchored_order_4_16_replaced':False,
        'lean_replayed_here':False,'constructor_queries':0,'whole_repository_verification':False}

def _entries(pin):
    entries = [pin['guard'],pin['inventory']]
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
    need(len(result) == 57,'Complete copied proof evidence set')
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
