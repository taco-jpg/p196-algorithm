import ast
import hashlib
import json
import re


def identity(value):
    b = value.encode('utf-8') if isinstance(value, str) else value
    return {'blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b)}


def text_of(value):
    return json.dumps(value, ensure_ascii=False, indent=2) + '\n'


def review(raw, configuration):
    checks = []

    def check(name, value):
        checks.append({'name': name, 'pass': bool(value)})

    for name, pin in configuration['inputs'].items():
        check('whole-input:' + name, identity(raw[name]) == pin)
    load = lambda name: json.loads(raw[name])
    index = load('author-index')
    for name, row in index['artifacts'].items():
        check('published-author-artifact:' + name, identity(raw[name]) == row['pin'])
    source = raw['CandidateForwardSetDiagnostics.lean.txt']
    plan = load('plan.json')
    gate = load('result.json')
    conf = load('configuration.json')
    closure = load('executed-closure')
    original_physical = load('physical-parent-bindings.json')
    current_physical = load('physical-read')
    parents = load('parent-sources.json')
    transport = load('object-transport.json')
    scope = load('author-scope.json')
    proof = load('proof-dispositions')
    history = load('reviewer-history')
    prep = load('preparation.json')
    fixed_source = {'blob': 'f66bae6dc3a486b32e34f80e43e882e53cec86ce',
                    'sha256': '5de3efcbfb96c5bce71a0cb019ede716b6c3d5295298c85302e90d12d31fc13c', 'bytes': 989}
    fixed_object = {'blob': 'b78c13db479ea4ece4ff57d694fa6f268b3c5a80',
                    'sha256': '428094f086bc3d25ae147fd7af4411a153d43211cecab49372ad9fe28da25109', 'bytes': 25920}
    module = 'P196.CandidateForwardSetDiagnostics'
    tuples = [('five_one_eighteen_retained', [5, 1, 18]),
              ('five_six_eight_retained', [5, 6, 8]),
              ('nine_nine_zero_retained', [9, 9, 0]),
              ('nine_nine_five_retained', [9, 9, 5])]
    names = ['CandidateForwardSetDiagnostics.' + n for n, _ in tuples]
    imports = lambda s: re.findall(r'^import\s+([\w.]+)\s*$', s, re.M)
    check('fixed-source-identity', identity(source) == fixed_source)
    check('one-direct-import', imports(source) == [conf['direct_import']] == ['P196.Agent124ForwardInvariant.A124W3Tree'])
    check('all-four-declarations-only', re.findall(r'^(?:private\s+)?(?:theorem|lemma|def|abbrev|axiom|opaque)\s+(\w+)', source, re.M) == [n for n, _ in tuples])
    check('no-unsafe-proof-shortcuts', re.search(r'\b(sorry|admit|native_decide|unsafe|axiom)\b', source) is None)
    declarations = []
    for (name, word), disposition, authored in zip(tuples, proof['declarations'], scope['propositions']):
        proposition = 'Agent124.CodeCert.R Agent124.FwdW3.fset [' + ','.join(map(str, word)) + '] = some 0'
        span = 'theorem ' + name + ' :\n    ' + proposition + ' := by decide'
        check('complete-proof:' + name, source.count(span) == 1)
        check('proof-disposition:' + name, disposition['endpoint'] == 'CandidateForwardSetDiagnostics.' + name and disposition['prefix'] == word and disposition['complete_proposition'] == proposition and disposition['complete_proof'] == 'by decide')
        check('author-proposition:' + name, authored['name'] == disposition['endpoint'] and authored['prefix'] == word and authored['proof'] == 'by decide' and authored['axioms'] == [])
        declarations.append({'name': disposition['endpoint'], 'complete_span': span, 'span_pin': identity(span), 'disposition': disposition})
    check('print-order', re.findall(r'^#print axioms (\w+)\s*$', source, re.M) == [n for n, _ in tuples])
    check('exact-endpoint-vectors', plan['endpoints'] == gate['endpoints'] == conf['endpoints'] == names)
    check('source-joins', plan['source'] == gate['source'] == scope['source'] == transport['source'] == prep['source'] == fixed_source)
    check('object-joins', gate['object'] == scope['object'] == transport['raw_object'] == fixed_object)
    check('plan-join', gate['plan'] == identity(raw['plan.json']))
    check('driver-join', gate['driver'] == prep['driver'] == identity(raw['driver.py']))
    check('closure-join', plan['input_closure'] == prep['closure'] == identity(raw['executed-closure']))
    check('native-gate-join', scope['native_result'] == transport['same_object_native_gate'] == identity(raw['result.json']))
    check('module-and-attempt', plan['module'] == gate['module'] == conf['module'] == module and plan['attempt'] == gate['attempt'] == 1)
    check('native-terminal-status', gate['status'] == 'PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT')
    check('native-parent-object-invariance', gate['inputs_unchanged'] is True and gate['same_object_unchanged'] is True)
    check('no-historical-rebuild-or-replay', gate['accepted_rebuilds'] == plan['accepted_rebuilds'] == plan['historical_proof_replays'] == 0)
    expected_limits = {'cpu_seconds': 1200, 'wall_seconds': 1210, 'address_space_bytes': 8589934592, 'threads': 1}
    check('exact-limits', plan['limits'] == conf['limits'] == closure['limits'] == expected_limits)
    check('pinned-compiler', plan['compiler'] == conf['compiler'] == closure['compiler'] and plan['compiler']['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    check('pinned-checker', plan['checker'] == conf['checker'] == closure['checker'] and plan['checker']['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9' and plan['checker']['commit'] == 'e11f65c651edd58d68ba260015d2bfde5102cd7f')
    check('three-ordered-stages', [s['name'] for s in gate['stages']] == ['strict', 'official-replay', 'imported-axioms'])
    for s in gate['stages']:
        name = s['name']
        check('complete-stage:' + name, s == load(name + '.json'))
        check('stage-success:' + name, s['exit_code'] == 0 and s['wall_timeout'] is False and s['status'] == 'PASS')
        check('stage-log:' + name, s['log_pin'] == identity(raw[name + '.log']))
        check('stage-limits:' + name, s['limits'] == expected_limits and len(s['cpu_affinity']) == 1)
        check('stage-environment:' + name, s['cwd'] == conf['native'] + '/sources' and s['LEAN_PATH'] == conf['native'] + '/lib' and s['PATH_compiler_prefix'] == plan['compiler']['path'].rsplit('/', 1)[0])
        expected_command = {'strict': [plan['compiler']['path'], '-j1', '-DwarningAsError=true', '-o', conf['native'] + '/attempt001/candidate.olean', conf['native'] + '/sources/P196/CandidateForwardSetDiagnostics.lean'],
                            'official-replay': [plan['checker']['path'], module],
                            'imported-axioms': [plan['compiler']['path'], '-j1', '-DwarningAsError=true', conf['native'] + '/attempt001/ImportedAudit.lean']}[name]
        check('stage-command:' + name, s['command'] == expected_command)
    exact_log = ''.join("'" + ep + "' does not depend on any axioms\n" for ep in names)
    check('strict-all-empty-axioms', raw['strict.log'] == exact_log and gate['strict_axioms'] == {ep: [] for ep in names})
    check('imported-all-empty-axioms', raw['imported-axioms.log'] == exact_log and gate['imported_axioms'] == {ep: [] for ep in names})
    check('empty-successful-replay-log', raw['official-replay.log'] == '')
    check('exact-imported-audit-source', raw['ImportedAudit.lean.txt'] == 'import ' + module + '\n' + ''.join('#print axioms ' + ep + '\n' for ep in names))
    rows = conf['accepted_rows']
    check('sixteen-complete-parent-records', len(rows) == len(closure['rows']) == len(original_physical) == len(parents) == gate['input_modules'] == prep['parents'] == 16)
    check('whole-parent-order', [r['module'] for r in rows] == [r['module'] for r in closure['rows']] == [r['module'] for r in original_physical] == list(parents))
    graph = {r['module']: r['imports'] for r in rows}
    check('unique-parent-modules', len(graph) == 16)
    observed = {r['role']: r for r in current_physical['rows']}
    check('fresh-pair-observation-count', len(observed) == 35 and current_physical['parent_pairs'] == 16 and current_physical['candidate_pairs'] == 1)
    for row, cr, old in zip(rows, closure['rows'], original_physical):
        n = row['module']
        check('whole-parent-source:' + n, identity(parents[n]) == row['source'])
        check('actual-parent-imports:' + n, imports(parents[n]) == row['imports'] == cr['imports'] == old['imports'])
        for kind in ['source', 'object']:
            o = observed['parent:' + n + ':' + kind]
            check('complete-parent-identity:' + n + ':' + kind, row[kind] == cr[kind] == old['observed'][kind]['pin'] == o['pin'])
            check('complete-parent-path:' + n + ':' + kind, cr[kind + '_path'] == old['observed'][kind]['path'] == o['path'])
            check('readonly-stable-parent:' + n + ':' + kind, old['observed'][kind]['mode'] == o['mode'] == 0o444 and old['observed'][kind]['stable'] is True and o['stable'] is True)
    reachable = set()
    def visit(n, active=()):
        if n == 'Std': return
        check('acyclic-project-edge:' + n, n not in active)
        if n in reachable: return
        check('closed-project-import:' + n, n in graph)
        if n not in graph or n in active: return
        reachable.add(n)
        for dep in graph[n]: visit(dep, active + (n,))
    visit(conf['direct_import'])
    check('minimal-exact-transitive-closure', reachable == set(graph))
    for role, pin in [('candidate:source', fixed_source), ('candidate:object', fixed_object), ('candidate:replayed_object', fixed_object)]:
        check('fresh-' + role, observed[role]['pin'] == pin and observed[role]['mode'] == 0o444 and observed[role]['stable'] is True)
    check('fresh-read-no-execution', current_physical['native_invocations'] == current_physical['codec_invocations'] == current_physical['forward_lookup_evaluations'] == 0)
    check('opaque-transport-exact-identity', transport['encoded_object'] == identity(raw['object.b64']))
    check('original-once-only-codec-boundary', transport['encoding'] == 'base64 with final LF' and transport['encoding_invocations'] == 1 and transport['decoding_invocations'] == 0)
    lookup = load('nine-nine-forward-fset-lookup.json')
    for entry, word in zip(lookup['results'], [[9, 9, 0], [9, 9, 5]]):
        check('retained-old-lookup-word:' + str(word), entry['word'] == word and entry['lookup'] == {'some': 0})
    check('retained-lookup-defining-source', lookup['lookup_defining_source'] in graph)
    for filename, pin in lookup['source_pins'].items():
        n = 'P196.Agent124ForwardInvariant.' + filename[:-5]
        check('lookup-record-source-pin:' + n, identity(parents[n]) == pin)
    check('R-definition-meaning', 'def R (t : CodeTree) (w : List Nat) : Option Nat := lookupC t (wordCode w)' in parents['P196.Agent117P2641.Agent124CodeCert'])
    check('exact-data-root-definition', 'def fset : CodeTree :=' in parents[conf['direct_import']])
    functions = [n.name for n in ast.walk(ast.parse(raw['driver.py'])) if isinstance(n, ast.FunctionDef)]
    check('complete-driver-function-inventory', set(functions) == {'pin', 'save', 'check_inputs', 'axiom_map', 'main', 'limits', 'stage'})
    driver_fragments = ['check_inputs()', "assert not directory.exists()", "assert pin(SOURCE.read_bytes())==result['source']", "assert pin(obj.read_bytes())==result['object']", "assert result['imported_axioms']==result['strict_axioms']", "assert list(result)==endpoints", "resource.setrlimit(resource.RLIMIT_AS", "resource.setrlimit(resource.RLIMIT_CPU", "os.killpg(p.pid,signal.SIGKILL)", "LEAN_NUM_THREADS='1'", "'-DwarningAsError=true'", "env.pop('LEAN_SYSROOT',None)"]
    for i, fragment in enumerate(driver_fragments): check('reviewed-driver-obligation:' + str(i), fragment in raw['driver.py'])
    check('shared-lock-wrapper', 'fcntl.flock(lock,fcntl.LOCK_EX)' in raw['run_once.py'] and 'STRICT_PASS_REPLAY_PENDING' in raw['run_once.py'])
    check('preparation-no-parent-builds', prep['native_invocations'] == prep['object_codecs'] == closure['native_invocations'] == closure['object_codecs'] == 0 and "assert pin(b)==old[kind]" in raw['prepare.py'])
    check('author-scope-zero-actual-credit', scope['actual196_restriction_credit'] == 0 and scope['actual196_resolved'] is False and scope['first_hit_k1_resolved'] is False and gate['actual196_resolved'] is False)
    check('historical-author-peer-pending-preserved', scope['independent_peer'] == 'PENDING')
    check('reviewer-history-no-candidate-change', history['candidate_changes'] == history['candidate_findings'] == [])
    failure = [c for c in checks if not c['pass']]
    scopes = ['Exact four concrete membership equalities only; some 0 supplies no reachability or exclusion.',
              'All original strict/replay/imported stages are reused without rerun.',
              'All 16 accepted parent pairs and their full transitive import closure are bound; no parent mathematical re-review or rebuild.',
              'Original opaque object transport is bound without encoding or decoding.',
              'Original arithmetic lookup report is retained as history; the finite set is not evaluated by this reviewer.',
              'Actual196, FirstHitSegment and the open k=1 ancestry obligations remain unresolved.',
              'Creation-time requested/pending peer label is immutable; actual current reviewer is /root/orbit_route.',
              'This peer is separate from Root canonical adoption and belongs outside the frozen CP159 forty endpoints.']
    audit = {'schema': 'p196.orbit.forward-diagnostics.independent-data-audit.v1', 'reviewer': '/root/orbit_route', 'status': 'PASS' if not failure else 'FAIL', 'checks': checks, 'passed': len(checks) - len(failure), 'failed': len(failure)}
    bindings = {'schema': 'p196.orbit.forward-diagnostics.complete-bindings.v1', 'reviewer': '/root/orbit_route', 'complete_source': source, 'complete_declarations': declarations, 'complete_plan': plan, 'complete_native_result': gate, 'complete_executed_closure': closure, 'complete_parent_authority_rows': rows, 'complete_original_physical_bindings': original_physical, 'complete_current_physical_read': current_physical, 'complete_author_scope': scope, 'complete_object_transport': transport, 'complete_proof_dispositions': proof, 'complete_reviewer_history': history, 'complete_scope_dispositions': scopes, 'input_identities': configuration['inputs'], 'candidate_findings': [], 'candidate_changes': []}
    report = {'schema': 'p196.orbit.forward-diagnostics.complete-independent-peer.v1', 'reviewer': '/root/orbit_route', 'status': 'PASS_COMPLETE_CURRENT_SOURCE_AND_NATIVE_METADATA' if not failure else 'FAIL', 'author_index': identity(raw['author-index']), 'source': fixed_source, 'object': fixed_object, 'native_gate': identity(raw['result.json']), 'complete_bindings': identity(text_of(bindings)), 'audit': identity(text_of(audit)), 'counts': {'data': len(checks), 'passed_data': len(checks) - len(failure), 'failed_data': len(failure), 'complete_current_proofs': 4, 'scope_dispositions': len(scopes), 'total_passed': len(checks) - len(failure) + 4 + len(scopes), 'parents': 16, 'actual196_restriction_credit': 0}, 'complete_mathematical_dispositions': declarations, 'scope_dispositions': scopes, 'current_author_peer_label_retained': scope['independent_peer'], 'native_invocations': 0, 'codec_invocations': 0, 'finite_lookup_evaluations': 0, 'candidate_findings': [], 'candidate_changes': [], 'canonical_adoption': 'SEPARATE_PENDING_ROOT_AUTHORITY'}
    return {'audit.json': text_of(audit), 'bindings.json': text_of(bindings), 'review.json': text_of(report)}
