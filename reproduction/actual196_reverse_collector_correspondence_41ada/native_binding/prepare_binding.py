#!/usr/bin/env python3
"""Freeze actual ProfileCollectorReverse1/4 as its own native evidence pin.
This is metadata/source assembly only. It never imports or executes the guard.
"""
from pathlib import Path
import ast, base64, gzip, hashlib, json, zipfile

WORK = Path('/workspace/scratch/41adaf5a294f')
HERE = WORK/'collector_reverse_correspondence/native_binding'
OUT = HERE/'source'
PROOF = 'dfa196_search/reverse_profile_proof'
PREFIX = 'P196.FoldedDFAMonitor.AnchoredReachableOrder.'
COMPILER = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
HELPER = '6060ede25bca29038521a3c6756fde10aaae89b5d9232bb217670ac51d047b1c'
REPORTS = {
 'collector_reverse': ('collector_reverse_correspondence','accepted_result',
  '7a3e06edd01f9f77114beb782e1e7776dacd6e0eb22d37903cd90a6eac968e8b',
  '4f58138e22898ba471bd0df84f1372599e45c7ac',1,4,77,816),
}
INVENTORY = '57853e8a89fc4650dcb98aa0964d8f894b9002a0a3f035b3279521e4afdf7ddc'
RESTORATION = '4393563b6ac518e91965acf7b91d0822f8d44e25bdeb5526f9f8efc0a519e677'
BODY = '4af9d5316331571462a745db040351131366d0566e5d3a4bff6c8e823003de47'
OLD_GUARD = '73c079b8d6648aa03a7a221ba8aef9beadfff3ccb9769656fdd25726245c6583'
FIELDS = ['source','object','compile_receipt','compile_log','source_snapshot',
          'invocation_receipt','official_receipt','replay_log','audit_source','audit_log']

def need(ok, message):
    if not ok: raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path, expected=None):
    raw = path.read_bytes()
    need(bool(raw), 'Empty input: '+str(path))
    if expected is not None:
        need(digest(raw) == expected, 'Input digest: '+str(path))
    return raw

def encoded(value):
    return (json.dumps(value,sort_keys=True,indent=2)+'\n').encode()

def main():
    need(not OUT.exists() and not (HERE/'reverse_profile_pin.json').exists(),
         'Refusing to overwrite a prior frozen binding')
    body = read(HERE/'gate_body.py.inc',BODY).decode()
    old = read(WORK/'inactive_tail_concrete_witness/native_binding/source/dfa196_search/inactive_profile_gate.py',OLD_GUARD).decode()
    helpers = old[old.index('def need('):old.index('def _inventory(')]
    closure = old[old.index('def _closure('):old.index('def _module(')]
    tail = old[old.index('def copy_gate_receipts('):]
    need(body.startswith(helpers) and closure in body and body.endswith(tail),
         'Original path/hash/audit/closure/copy helper bytes changed')
    payload, pin, groups, specs = {}, {}, {}, []
    def put(relative, raw):
        need(relative not in payload, 'Duplicate output: '+relative)
        payload[relative] = raw
        return {'path':relative,'bytes':len(raw),'sha256':digest(raw)}
    def proof(relative, raw):
        return put(PROOF+'/'+relative+('.txt' if relative.endswith('.lean') else ''),raw)

    pin = {'schema':'p196-reverse-profile-proof-pin-v1','status':'FULL_KERNEL_PASS',
           'project':'ProfileCollectorReverse','module_count':1,'endpoint_count':4,
           'publication_commits':{k:v[3] for k,v in REPORTS.items()},
           'reports':{},'plans':{},'wrappers':{},'reviews':{},'snapshots':{},'harnesses':{},
           'runtime':{},'proofs':{},'dependencies':{}}
    original_base = original_toolchain = original_checker = None
    for name,(directory,accepted,report_sha,commit,nmods,neps,nimports,nprotected) in REPORTS.items():
        b = WORK/directory
        a = b/accepted
        raw_report = read(a/'verification.json',report_sha)
        need(raw_report == read(b/'verification.json',report_sha),'Current primary report differs')
        report = json.loads(raw_report)
        manifest = json.loads(read(a/'accepted_result_manifest.json'))
        need(report['status'] == 'PASS' and report['module_count'] == nmods and
             report['fresh_endpoint_audits'] == neps and report['fresh_kernel_replays'] == nmods and
             len(report['modules']) == nmods and report['protected_file_count'] == nprotected,
             'Incomplete original acceptance')
        plan_raw = read(a/'execution/plan.json',report['plan_sha256'])
        plan = json.loads(plan_raw)
        wrapper_raw = read(a/'execution/run_first_replay.py',report['wrapper_sha256'])
        review_raw = read(a/'execution/independent_replay_review.json',
                          report['independent_execution_review_sha256'])
        review = json.loads(review_raw)
        snapshot_raw = encoded(report['protected_inputs'])
        hraw = read(b/'harness/compile_new_module.py')
        harness_sha = digest(hraw)
        need(report['compiler_sha256'] == COMPILER and report['checker_sha256'] == CHECKER and
             report['helper_sha256'] == HELPER and report['accepted_dependency_modules'] == nimports,
             'Original tool/import identity')
        relative = 'groups/'+name+'/'
        for field,filename,raw in [
            ('reports','verification.json',raw_report),('plans','plan.json',plan_raw),
            ('wrappers','run_first_replay.py',wrapper_raw),
            ('reviews','independent_replay_review.json',review_raw),
            ('snapshots','protected_files.json',snapshot_raw),
            ('harnesses','compile_new_module.py.txt',hraw)]:
            pin[field][name] = proof(relative+filename,raw)
        groups[name] = {'modules':nmods,'endpoints':neps,'imports':nimports,'protected_files':nprotected,
                        'report_sha256':report_sha,'plan_sha256':digest(plan_raw),
                        'wrapper_sha256':digest(wrapper_raw),'review_sha256':digest(review_raw),
                        'review_status':review['status'],'snapshot_sha256':digest(snapshot_raw),
                        'harness_sha256':harness_sha}
        for row in report['modules']:
            short,module = row['name'],row['module']
            need(module == PREFIX+short, 'Wrong module namespace')
            file_rows = {r['path']:r for r in row['files']}
            def actual(relative):
                r = file_rows[relative]
                raw = read(a/relative,r['sha256'])
                need(len(raw) == r['bytes'],'Actual evidence size')
                return raw
            evidence = 'evidence/'+short+'/'
            stem = module.replace('.','/')
            values = {
                'source':actual('sources/'+stem+'.lean.txt'),
                'compile_receipt':actual(evidence+'compile_receipt.json'),
                'compile_log':actual(evidence+'compiler.log'),
                'source_snapshot':actual(evidence+'source.lean.snapshot'),
                'invocation_receipt':actual(evidence+'invocation.json'),
                'official_receipt':actual(evidence+'official/receipt.json'),
                'replay_log':actual(evidence+'official/official_kernel_replay.log'),
                'audit_source':actual(evidence+'official/AxiomAudit.lean.txt'),
                'audit_log':actual(evidence+'official/imported_axiom_audit.log'),
            }
            transport = row['object_transport']
            raw_transport = read(a/transport['path'],transport['sha256'])
            gz = base64.b64decode(raw_transport,validate=False)
            need(len(raw_transport) == transport['bytes'] and digest(gz) == transport['gzip_sha256'] and
                 len(gz) == transport['gzip_bytes'],'Exact accepted compressed object')
            obj = gzip.decompress(gz)
            need(digest(obj) == row['object_sha256'] == transport['decoded_sha256'] and
                 len(obj) == row['object_bytes'] == transport['decoded_bytes'] and obj.startswith(b'olean'),
                 'Actual accepted object bytes')
            values['object'] = obj
            cr = json.loads(values['compile_receipt'])
            official = json.loads(values['official_receipt'])
            inv = json.loads(values['invocation_receipt'])
            need(cr['status'] == 'COMPILER_SUCCESS' and official['status'] == inv['status'] == 'PASS' and
                 cr['harness_sha256'] == harness_sha and cr['compiler_sha256'] == COMPILER and
                 official['before'] == official['after'] == plan['closures'][short] and
                 inv['protected_before'] == inv['protected_after'] == report['protected_inputs'],
                 'Actual compile/replay snapshot binding')
            need(digest(values['source']) == digest(values['source_snapshot']) == row['source_sha256'] and
                 digest(values['compile_receipt']) == row['compile_receipt_sha256'] and
                 digest(values['official_receipt']) == row['official_receipt_sha256'] and
                 digest(values['invocation_receipt']) == row['invocation_receipt_sha256'],
                 'Accepted primary row mismatch')
            if original_base is None:
                original_base, original_toolchain = cr['LEAN_PATH'],cr['LEAN_SYSROOT']
                original_checker = official['steps'][0]['command'][0]
            need((cr['LEAN_PATH'],cr['LEAN_SYSROOT'],official['steps'][0]['command'][0]) ==
                 (original_base,original_toolchain,original_checker),'Mixed original runtime roots')
            paths = {'source':'lean/'+stem+'.lean','object':'lean/'+stem+'.olean',
                     'compile_receipt':evidence+'compile_receipt.json','compile_log':evidence+'compiler.log',
                     'source_snapshot':evidence+'source.lean.snapshot','invocation_receipt':evidence+'invocation.json',
                     'official_receipt':evidence+'official/receipt.json',
                     'replay_log':evidence+'official/official_kernel_replay.log',
                     'audit_source':evidence+'official/AxiomAudit.lean','audit_log':evidence+'official/imported_axiom_audit.log'}
            pin['proofs'][short] = {'module':module,'endpoints':row['endpoints'],
                                   **{f:proof(paths[f],values[f]) for f in FIELDS}}
            specs.append({'short':short,'module':module,'group':name,'source':row['source_sha256'],
                          'object':row['object_sha256'],'object_bytes':row['object_bytes'],
                          'endpoints':row['endpoints'],'harness':harness_sha,
                          'compile_command':cr['command'],'closure_modules':row['closure_modules'],
                          'file_sha256':{f:digest(values[f]) for f in FIELDS}})

    inv_raw = read(WORK/'collector_reverse_correspondence/harness/import_inventory.json',INVENTORY)
    pin['inventory'] = proof('provenance/reverse_collector_import_inventory.json',inv_raw)
    restored_raw = read(WORK/'inactive_tail_concrete_witness/import_recovery/accepted_imports_restoration.json',RESTORATION)
    pin['restoration'] = proof('provenance/additional_9_imports_restoration.json',restored_raw)
    dependencies = {}
    dependency_inputs = {
        'profile_report': ('inactive_tail_concrete_witness/verification.json',
            'dependencies/profile_witness_1_9_verification.json',
            'b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee'),
        'profile_pin': ('inactive_tail_concrete_witness/native_binding/inactive_profile_pin.json',
            'dependencies/inactive_profile_1_9_pin.json',
            '63245a3e353e15f3d577d5f31e0f7326ff1c5ee85df45f90ede9104b144491ee'),
        'native_report': ('inactive_tail_canonicalization/native_witness/verification.json',
            'dependencies/native_witness_1_5_verification.json',
            '177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38'),
        'tail_pin': ('inactive_tail_canonicalization/native_binding/inactive_tail_pin.json',
            'dependencies/inactive_tail_2_19_pin.json',
            'e8b92694b74b3c6c19f2305ae8288c6b2461ea77437a357703d4f2f5a0776ac9'),
        'incoming_pin': ('inactive_tail_concrete_witness/source_packet/accepted_api/incoming_profile_pin.json',
            'dependencies/incoming_profile_9_62_pin.json',
            '2d29824216af8a8b13b9bee7176493d33464cc6fea4a21478ca913f66d513c78'),
    }
    for name,(source,relative,sha) in dependency_inputs.items():
        pin['dependencies'][name] = proof(relative,read(WORK/source,sha))
        dependencies[name] = {'relative':relative,'sha256':sha}
    # Reuse the exact already-bound factoring metadata; no original archive intake repeats.
    factoring_metadata = WORK/'inactive_tail_concrete_witness/native_binding/source/dfa196_search/inactive_profile_proof'
    metadata_inputs = {
        'factoring_manifest': ('dependencies/factoring_5_accepted_objects.json',
            'a05489e7967057e07dcb57faa86af0303d74350dd909a74cfcec2c9590317fc7'),
        'factoring_report': ('dependencies/factoring_5_35_verification.json',
            'ebf278d043ec46d3600922adecdcb6023be58ec4f66afeb1f6da14a63ba1d7ea'),
    }
    for name,(relative,sha) in metadata_inputs.items():
        raw = read(factoring_metadata/relative,sha)
        pin['dependencies'][name] = proof(relative,raw)
        dependencies[name] = {'relative':relative,'sha256':sha}
    runtime = {}
    runtime_inputs = {
        'sdk': ('anchored_successor_normalization/recovery/sdk_restore_receipt.json',
                'provenance/sdk_restore_receipt.json','a7e560076300c0803cc22748ed4105aae67172c24ef1b8a2f01eb22522d9236d'),
        'checker': ('anchored_successor_normalization/recovery/checker_restore_receipt.json',
                    'provenance/checker_restore_receipt.json','d38d0b1ec22b61f4a7f047a670c9209e65f622e0d28f05eb49f475280947e0f1'),
        'official_helper': ('anchored_reachable_normalization/official_gate/replay_owned_module.py',
                            'provenance/replay_owned_module.py.txt',HELPER),
    }
    for name,(source,relative,sha) in runtime_inputs.items():
        pin['runtime'][name] = proof(relative,read(WORK/source,sha))
        runtime[name] = {'relative':relative,'sha256':sha}
    need(len(specs) == 1 and [s['short'] for s in specs] ==
         ['ProfileCollectorReverse'] and
         sum(len(s['endpoints']) for s in specs) == 4, 'Exact new1/4 scope')
    constants = {
        'SCHEMA':pin['schema'],'PROJECT':pin['project'],'PROOF_DIRECTORY':PROOF,
        'PIN_FILE':'reverse_profile_gate_pin.json',
        'IDENTITY_FILE':'reverse_profile_gate_identity.json',
        'EMPTY_SHA':digest(b''),'COMPILER_SHA':COMPILER,'CHECKER_SHA':CHECKER,
        'HELPER_SHA':HELPER,'MEMORY_LIMIT':8589934592,
        'ORIGINAL_BASE':original_base,'ORIGINAL_TOOLCHAIN':original_toolchain,
        'ORIGINAL_CHECKER':original_checker,'INVENTORY_SHA':INVENTORY,'RESTORATION_SHA':RESTORATION,
        'PUBLICATION_COMMITS':pin['publication_commits'],
        'PROOF_FIELDS':FIELDS,'SPECS':specs,'GROUPS':groups,'RUNTIME':runtime,'DEPENDENCIES':dependencies,
    }
    header = ('"""Bind actual ProfileCollectorReverse1/4 acceptance for the P196 native constructor.\n'
              'This reads original proof evidence only; it never invokes Lean, a solver, or a checker.\n'
              'The original profile1/9, tail2/19, incoming9/62, anchored4/16 and reachable4/10 gates remain separate.\n"""\n'
              'from pathlib import Path, PurePosixPath\nimport hashlib, json, os, re\n\n')
    for name,value in constants.items():
        header += name+' = '+repr(value)+'\n'
    header += "ALLOWED_AXIOMS = {'propext','Classical.choice','Quot.sound'}\n\n"
    guard = (header+body).encode()
    ast.parse(guard.decode(),filename='reverse_profile_gate.py')
    pin['guard'] = put('dfa196_search/reverse_profile_gate.py',guard)
    need(len(payload) == 29, 'Complete exact29 native proof inputs')
    pin_raw = encoded(pin)
    manifest = {
        'schema':'p196-reverse-profile-native-binding-source-v1',
        'status':'PREPARED_ACTUAL_ACCEPTANCE_BOUND_GUARD_NOT_EXECUTED',
        'module_count':1,'endpoint_count':4,'proof_groups':{'collector_reverse':[1,4]},
        'pin_sha256':digest(pin_raw),'guard_sha256':digest(guard),
        'source_group':'reverse_profile_lean_gate','source_file_count':len(payload),
        'source_files':{p:{'sha256':digest(raw),'bytes':len(raw)} for p,raw in sorted(payload.items())},
        'publication_commits':pin['publication_commits'],
        'previous_guard_sha256':OLD_GUARD,'shared_helpers_exact':True,
        'body_sha256':BODY,'builder_sha256':digest(Path(__file__).read_bytes()),
        'compiler_calls':0,'checker_calls':0,'old_proof_replays':0,'guard_calls':0,
        'controls':0,'solver_calls':0,'candidate_claim':False,'P196_resolved':False,
        'semantic_scope':'Same accepted concrete_profile_witness Rc/Z/last/raw and canonical collectors satisfy group-to-Rc and route-to-SuZ reverse disjunctions simultaneously. Only allocated nonsingleton domains; singleton aliases and all45 finish sources retained. Prior original Closed/Safe/196 seed, unknown20<=K<=N, inactive-tail and both-coordinate support remain separately bound. No arbitrary-collector-assignment or concrete DIMACS/full-CNF equivalence claim',
        'inherited_profile_witness_1_9_unchanged':True,
        'inherited_tail_2_19_unchanged':True,'inherited_incoming_9_62_unchanged':True,
        'inherited_anchored_4_16_unchanged':True,
        'inherited_reachable_4_10_unchanged':True,
    }
    OUT.mkdir()
    for relative,raw in sorted(payload.items()):
        p=OUT/relative
        p.parent.mkdir(parents=True,exist_ok=True)
        with p.open('xb') as f: f.write(raw)
        need(p.read_bytes() == raw,'New copied-byte readback mismatch')
    for filename,raw in [('reverse_profile_pin.json',pin_raw),('binding_manifest.json',encoded(manifest))]:
        with (HERE/filename).open('xb') as f: f.write(raw)
    print(json.dumps({'status':manifest['status'],'source_files':len(payload),
                      'guard_sha256':digest(guard),'pin_sha256':digest(pin_raw),
                      'manifest_sha256':digest(encoded(manifest)),
                      'compiler_calls':0,'checker_calls':0,'guard_calls':0,'controls':0,'solver_calls':0}))

if __name__ == '__main__':
    main()


