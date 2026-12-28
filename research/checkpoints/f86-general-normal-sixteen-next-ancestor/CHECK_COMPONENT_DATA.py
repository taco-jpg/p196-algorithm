import base64
import gzip
import hashlib
import json
import pathlib
import re
import sys


def fingerprint(data):
    if isinstance(data, str):
        data = data.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(), 'mode': '100644'}


def header(source, name):
    start = source.index('theorem ' + name)
    return source[start:source.index(':=', start)].rstrip()


def split(h):
    depth = 0
    for i in range(h.index('('), len(h)):
        depth += (h[i] == '(') - (h[i] == ')')
        if h[i] == ':' and depth == 0:
            return h[:i], h[i + 1:].strip()
    raise ValueError('header')


def groups(h):
    binders, _ = split(h)
    i, result = binders.index('('), []
    while i < len(binders):
        if binders[i] != '(':
            i += 1
            continue
        j, depth = i + 1, 1
        while depth:
            depth += (binders[j] == '(') - (binders[j] == ')')
            j += 1
        result.append(binders[i:j])
        i = j
    return result


def argument_names(h):
    return [name for group in groups(h) for name in group[1:-1].split(':', 1)[0].split()]


def verify(packet):
    packet = pathlib.Path(packet)
    checks = []
    def ck(name, value):
        checks.append({'check': name, 'pass': bool(value)})
    def txt(name):
        return (packet / name).read_text()
    def obj(name):
        return json.loads(txt(name))
    def fp(name):
        return fingerprint((packet / name).read_bytes())
    module = 'NormalSixteenNextAncestor'
    name = 'same_u26_nine_one_nine_next_ancestor'
    parent_name = 'same_u26_nine_one_nine_nine_next_rows'
    source, audit = txt(module + '.lean'), txt(module + 'Audit.lean')
    sh, ah = header(source, name), header(audit, 'literal_' + name)
    parent_source = txt('references/NormalSixteenNineFilter.lean')
    parent_audit = txt('references/NormalSixteenNineFilterAudit.lean')
    ph = header(parent_source, parent_name)
    pal = header(parent_audit, 'literal_' + parent_name)
    original = txt('references/UniformNineEntry.lean')
    original_header = header(original, 'same_u26_nine_enters_uniform_phase')
    retention = obj('PARENT_CONCLUSION_RETENTION.json')
    interfaces = obj('PUBLIC_INTERFACES.json')
    scope, component = obj('SOURCE_SCOPE.json'), obj('COMPONENT_REPORT.json')
    ck('single unchanged parent import', re.findall(r'^import .*$', source, re.M) == ['import NormalSixteenNineFilter'])
    ck('same 51 source and literal arguments', len(argument_names(sh)) == 51 and argument_names(sh) == argument_names(ah))
    ck('same exact parent telescope', groups(sh) == groups(ph) == groups(ah))
    ck('exact original49 plus two existing branch arguments', groups(sh)[:len(groups(original_header))] == groups(original_header) and
       argument_names(sh)[:-2] == argument_names(original_header) and argument_names(sh)[-2:] == ['hOne', 'hNine'])
    ck('current interface records exact', interfaces[name]['header'] == sh and interfaces[name]['literal_audit_header'] == ah and interfaces[name]['argument_names'] == argument_names(sh))
    ck('whole parent source conclusion retained literally', retention['source_conclusion'] == split(ph)[1] and
       split(sh)[1] == '(\n    ' + split(ph)[1] + ') ∧\n    ' + retention['new_appendix'])
    ck('whole parent expanded literal conclusion retained literally', retention['literal_conclusion'] == split(pal)[1] and
       split(ah)[1] == '(\n    ' + split(pal)[1] + ') ∧\n    ' + retention['new_literal_appendix'])
    ck('no new public hypothesis or width premise', retention['only_added_hypotheses'] == [] and scope['new_width_premises'] == component['new_width_premises'] == 0)
    ck('new appendix is conditional only on existing Q30nine state', retention['new_appendix'].startswith('(Q U L 30 = 9 →'))
    ck('SAME A P U variables retained', '(A P U : Nat → Nat)' in sh and '∃' not in retention['new_appendix'])
    matched = '(A 32 = (P 32 - A 31) + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32))'
    ck('both new matched definitions fully expanded in audit', retention['new_literal_appendix'] == retention['new_appendix'].replace('Matched A V 32 (P 32 - A 31)', matched))
    ck('all inherited literal predicates remain expanded', not any(re.search(r'\b' + x + r'\b', ah)
       for x in ['Matched', 'CarryTransfer', 'Frame', 'NineNextRows', 'EighteenNextRows', 'SixteenExitRows']))
    ck('audit direct same51 argument application', name + ' ' + ' '.join(argument_names(sh)) in audit)
    ck('no trusted placeholder', not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b', source + audit))
    ck('seven new scalar helpers and four row copies', scope['new_scalar_proofs'] == 7 and scope['exact_private_row_copies'] == 4 and len(re.findall(r'^private theorem ', source, re.M)) == 11)
    copy = obj('EXACT_PRIVATE_COPIES.json')
    ck('exact four narrow row copies named', [x['name'] for x in copy['copies']] == ['row_bit', 'row_low', 'row_high', 'row_grow'])
    for row in copy['copies']:
        ck('exact old private row copy ' + row['name'], source.count(row['text']) == parent_source.count(row['text']) == 1 and
           fingerprint(row['text']) == {k: row[k] for k in ['bytes', 'sha256', 'git_blob_sha1', 'mode']})
    body = txt('ACTUAL_BODY.lean.txt')
    ck('whole public proof body present once', source.count(body) == 1)
    ck('same old conclusion preserved before consequence', 'refine ⟨current, ?_⟩' in body and 'intro hQ30' in body)
    ck('large aggregate parent context pruned', 'clear current' in body and 'clear rows' in body)
    ck('existing generic matched transfer used directly', 'same_matched_ancestor_transfer A P V 31 (A 31)' in body)
    ck('existing generic terminal room used directly', 'matched_terminal_room A V 32 (P 32 - A 31)' in body)
    ck('normal transfer is normalized before small scalar application',
       'have he : A 32 + A 31 = P 32 + 9 * carry A (V - 32) := normal.1' in body and
       'exact normal_transfer_subtraction _ _ _ _ pBounds.1 he' in body)
    ck('no old finite enumeration or generic reproof', copy['finite_enumerations'] == copy['reproven_generic_transfers'] == 0 and
       scope['generic_matched_transfer_reproofs'] == scope['generic_matched_room_reproofs'] == 0)

    refs = obj('REFERENCE_BINDINGS.json')
    ck('correct immutable parent and complete readback', refs['parent']['commit'] == retention['parent_commit'] == 'e6ebad64d3d22e70ad78b28025ba536a7fdc4b71' and
       refs['parent']['readback'] == retention['parent_readback'] == 'd75f9024e7fc96711dee455d8932e2267ee2d65d')
    for file, pin in refs['rows'].items():
        ck('complete reference body ' + file, fp('references/' + file) == pin)
    parent_run = obj('references/PARENT_LEAN_VERIFICATION.json')
    ck('parent source and audit match saved checked report', parent_run['source'] == fp('references/NormalSixteenNineFilter.lean') and parent_run['audit'] == fp('references/NormalSixteenNineFilterAudit.lean'))
    ck('existing parent three-stage success reused', parent_run['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and len(parent_run['stages']) == 3 and all(x['returncode'] == 0 for x in parent_run['stages']))
    deps = obj('INPUT_OBJECT_BINDINGS.json')
    ck('exact32 existing checked object dependencies', len(deps) == component['dependency_count'] == 32)
    ck('direct parent object pin matches saved parent result', deps['/workspace/scratch/cap-normal-sixteen-nine-filter-0001/NormalSixteenNineFilter.olean'] == parent_run['object']['sha256'])
    for api, report_file in zip(refs['reused_public_APIs'], ['MATCHED_TRANSFER_LEAN_VERIFICATION.json', 'MATCHED_ROOM_LEAN_VERIFICATION.json']):
        saved = obj('references/' + report_file)
        ck('full existing public API header ' + api['theorem'], header(txt('references/' + api['file']), api['theorem']) == api['complete_header'])
        ck('existing API checked source binding ' + api['theorem'], saved['source'] == api['source'] == fp('references/' + api['file']))
        ck('existing API checked object binding ' + api['theorem'], deps[api['object_path']] == api['object']['sha256'] and all(s['object'] == api['object'] for s in saved['stages']))
        ck('existing API saved three stages reused only ' + api['theorem'], len(saved['stages']) == 3 and all(s['returncode'] == 0 and s['timed_out'] is False for s in saved['stages']))

    run = obj('LEAN_VERIFICATION.json')
    ck('current exact checked source audit and status', run['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and run['source'] == fp(module + '.lean') and run['audit'] == fp(module + 'Audit.lean'))
    ck('strict unchanged isolated resource bounds', run['limits'] == {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864})
    ck('three actual selected processes in order', run['launch_attempts'] == run['native_processes_started'] == len(run['stages']) == 3 and [s['stage'] for s in run['stages']] == ['compile', 'official_replay', 'imported_audit'])
    for stage in run['stages']:
        n = stage['stage']
        ck('current stage PASS within bound ' + n, stage['returncode'] == 0 and stage['timed_out'] is False and 0 < stage['seconds'] < 60)
        ck('whole original stage log ' + n, fp(stage['log']) == stage['log_binding'])
        ck('whole original measured resource receipt ' + n, fp(stage['resource_receipt_file']) == stage['resource_receipt'])
        receipt = obj(stage['resource_receipt_file'])
        ck('measured child resource values ' + n, receipt['memory'] == [8589934592, 8589934592] and receipt['cpu'] == [60, 60] and receipt['stack'] == [67108864, 67108864] and len(receipt['affinity']) == 1)
        ck('same exact object throughout ' + n, stage['object'] == run['object'] == component['object'])
        ck('all input runtime and foundation postchecks ' + n, stage['dependency_objects_unchanged'] is True and stage['foundation_unchanged'] is True and stage['runtime_unchanged'] is True)
        if n == 'official_replay':
            ck('official same-module replay command', stage['command'] == ['/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker', module])
        else:
            ck('strict current Lean command ' + n, stage['command'][1:6] == ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false'] and
               stage['command'][6:] == (['-o', module + '.olean', module + '.lean'] if n == 'compile' else [module + 'Audit.lean']))
    ck('empty official replay payload', txt('official_replay.log') == '')
    for log_file, theorem in [('compile.log', 'P196.Research.' + module + '.' + name), ('imported_audit.log', 'P196.Research.' + module + 'Audit.literal_' + name)]:
        match = re.fullmatch("'" + re.escape(theorem) + "'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]\\s*", txt(log_file))
        ck('entire exact axiom log ' + log_file, match is not None and 'sorryAx' not in txt(log_file))
        ax = {s.strip() for s in match.group(1).split(',')} if match else set()
        ck('only standard axioms ' + log_file, ax == set(run['axioms']) == {'propext', 'Classical.choice', 'Quot.sound'})
    encoding = obj('OBJECT_ENCODING.json')
    pieces, offset = [], 0
    for i, part in enumerate(encoding['parts']):
        text = txt(part['path'])
        data = base64.b64decode(text.rstrip('\n'), validate=True)
        ck('ordered exact carrier part ' + str(i), part['index'] == i and part['offset'] == offset and fingerprint(text) == part['encoded'] and fingerprint(data) == part['decoded'])
        pieces.append(data)
        offset += len(data)
    packed = b''.join(pieces)
    raw = gzip.decompress(packed)
    ck('complete gzip carrier identity', fingerprint(packed) == encoding['gzip'])
    ck('complete checked raw object identity', fingerprint(raw) == encoding['object'] == run['object'])
    ck('physical checked object equality', (packet.parent / (module + '.olean')).read_bytes() == raw)
    for path, sha in deps.items():
        ck('current dependency remains exact ' + pathlib.Path(path).name, hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest() == sha == run['dependency_objects_before'][path]['sha256'])

    old_prefix = 'history/attempt1/'
    failure = obj(old_prefix + 'LEAN_VERIFICATION.json')
    fs = failure['stages'][0]
    ck('first actual failure fully retained', failure['status'] == 'FAILED' and len(failure['stages']) == failure['native_processes_started'] == 1 and fs['returncode'] == 1 and fs['timed_out'] is False)
    ck('failed source audit and log exact', failure['source'] == fp(old_prefix + module + '.lean') and failure['audit'] == fp(old_prefix + module + 'Audit.lean') and fs['log_binding'] == fp(old_prefix + 'compile.log'))
    ck('failed elaboration not accepted', 'sorryAx' in txt(old_prefix + 'compile.log') and 'object' not in failure and 'object' not in fs)
    ck('actual failure was numeric index mismatch', 'A (31 + 1)' in txt(old_prefix + 'compile.log') and 'P (31 + 1)' in txt(old_prefix + 'compile.log'))
    repair = obj('EXACT_ATTEMPT2_REPAIR.json')
    ck('repair record matches actual failed stage', repair['actual_failure'] == fs and repair['failed_source'] == failure['source'])
    old_body, current_body = txt(old_prefix + 'ACTUAL_BODY.lean.txt'), txt('ACTUAL_BODY.lean.txt')
    ck('unique exact proof correction', old_body.count(repair['old']) == current_body.count(repair['new']) == 1 and old_body.replace(repair['old'], repair['new'], 1) == current_body)
    old_helpers, current_helpers = txt(old_prefix + 'NEW_LEMMAS.lean.txt'), txt('NEW_LEMMAS.lean.txt')
    ck('single isolated subtraction helper addition', current_helpers == old_helpers + repair['new_private_helper'])
    old_source = txt(old_prefix + module + '.lean')
    expected = old_source.replace(old_helpers, current_helpers, 1).replace(old_body, current_body, 1)
    ck('full exact two-step correction image', expected == source)
    ck('full exact correction inverse', source.replace(current_body, old_body, 1).replace(current_helpers, old_helpers, 1) == old_source)
    ck('full audit and public header unchanged by actual repair', txt(old_prefix + module + 'Audit.lean') == audit and header(old_source, name) == sh)
    ck('no old dependency or limit change in current correction', obj(old_prefix + 'INPUT_OBJECT_BINDINGS.json') == deps and failure['limits'] == run['limits'])
    ck('all four actual component processes accounted', component['selected_component_Lean_processes'] == 3 and component['total_current_component_Lean_processes'] == 4 and len(component['failed_Lean_attempts']) == 1)
    ck('no full original196 or native admission claim', component['full_original196_endpoint_compiled'] is False and scope['full_original196_endpoint_acceptance'] is False and scope['native_gate_approval'] is False)
    ck('no old suites native workflow or provider action', component['accepted_pool_change'] == component['native_workflow_calls'] == component['provider_calls'] == component['old_finite_enumeration_reruns'] == scope['old_Lean_reruns'] == 0)
    ck('no unestablished runtime or global mathematical claim', scope['historical_full5145_runtime_equivalence_established'] is False and scope['no_realizability_or_branch_exhaustion_claim'] is True and scope['P196'] == component['P196'] == 'UNDECIDED')
    return {'schema': 1, 'status': 'PASS' if all(c['pass'] for c in checks) else 'FAIL',
            'check_count': len(checks), 'failed': sum(not c['pass'] for c in checks), 'checks': checks,
            'current_DATA_executions': 1, 'Lean_executions_by_this_checker': 0,
            'historical_suite_executions': 0, 'finite_enumerations': 0, 'provider_calls': 0}


if __name__ == '__main__':
    result = verify(sys.argv[1])
    with pathlib.Path(sys.argv[2]).open('x') as f:
        json.dump(result, f, indent=2)
        f.write('\n')
    print(json.dumps({'status': result['status'], 'checks': result['check_count'], 'failed': result['failed'],
                      'failed_records': [r for r in result['checks'] if not r['pass']]}))
