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
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mode': '100644'}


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

    module = 'NormalSixteenEighteenNineExclusion'
    generic = 'fourteen_eight_eighteen_excludes_next_nine'
    name = 'same_u26_nine_one_nine_eighteen_excludes_nine'
    parent_name = 'same_u26_nine_one_nine_repeated_nine_rows'
    source, audit = txt(module + '.lean'), txt(module + 'Audit.lean')
    sh, ah = header(source, name), header(audit, 'literal_' + name)
    gh, gah = header(source, generic), header(audit, 'literal_' + generic)
    parent_source = txt('references/NormalSixteenNineReturn.lean')
    parent_audit = txt('references/NormalSixteenNineReturnAudit.lean')
    ph, pah = header(parent_source, parent_name), header(parent_audit, 'literal_' + parent_name)
    original = header(txt('references/UniformNineEntry.lean'), 'same_u26_nine_enters_uniform_phase')
    retention, interfaces = obj('PARENT_CONCLUSION_RETENTION.json'), obj('PUBLIC_INTERFACES.json')
    component, scope = obj('COMPONENT_REPORT.json'), obj('SOURCE_SCOPE.json')
    run, deps = obj('LEAN_VERIFICATION.json'), obj('INPUT_OBJECT_BINDINGS.json')
    ck('exact two direct imports', re.findall(r'^import .*$', source, re.M) == [
        'import NormalSixteenNineReturn', 'import ComplementaryFutureNineEighteenNine'])
    ck('exact original49 plus existing hOne hNine', groups(sh)[:len(groups(original))] == groups(original)
       and argument_names(sh)[:-2] == argument_names(original) and argument_names(sh)[-2:] == ['hOne', 'hNine'])
    ck('same51 source parent and literal arguments', len(argument_names(sh)) == 51 and groups(sh) == groups(ph) == groups(ah))
    ck('generic25 source and literal argument interface', len(argument_names(gh)) == 25 and groups(gh) == groups(gah)
       and split(gh)[1] == split(gah)[1])
    for theorem, h, a in [(generic, gh, gah), (name, sh, ah)]:
        ck('complete current header ' + theorem, interfaces[theorem]['header'] == h
           and interfaces[theorem]['literal_audit_header'] == a
           and interfaces[theorem]['argument_names'] == argument_names(h))
        ck('literal direct application ' + theorem, theorem + ' ' + ' '.join(argument_names(h)) in audit)
    ck('complete report interfaces', component['public_interfaces'] == interfaces)
    ck('whole parent source conclusion retained', retention['source_conclusion'] == split(ph)[1]
       and split(sh)[1] == '(\n    ' + split(ph)[1] + ') ∧\n    ' + retention['new_appendix'])
    ck('whole expanded parent literal conclusion retained', retention['literal_conclusion'] == split(pah)[1]
       and split(ah)[1] == '(\n    ' + split(pah)[1] + ') ∧\n    ' + retention['new_literal_appendix'])
    ck('exact new guarded consequence', retention['new_appendix'] == retention['new_literal_appendix'] ==
       '(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9)')
    ck('all inherited row and matched predicates expanded', not any(re.search(r'\b' + x + r'\b', ah) for x in
       ['Matched', 'CarryTransfer', 'Frame', 'NineNextRows', 'NineReturnRows', 'EighteenNextRows', 'SixteenExitRows']))
    ck('SAME A P U with no additional actual premise', '(A P U : Nat → Nat)' in sh and
       retention['only_added_hypotheses'] == component['new_public_assumptions'] == scope['new_public_assumptions'] == [])
    ck('no added actual width', component['new_actual_width_premises'] == scope['new_actual_width_premises'] == 0)
    ck('generic obstruction has no ancestor frame premise', all(x not in argument_names(gh) for x in ['A', 'P', 'V', 'W'])
       and 'Frame' not in gh and '(hi : i + 3 < L)' in gh)
    ck('no forbidden proof placeholder', not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b', source + audit))
    copy = obj('EXACT_PRIVATE_COPIES.json')
    ck('exact five private-copy names', [r['name'] for r in copy['copies']] ==
       ['row_bit', 'row_low', 'row_high', 'row_ng', 'current_nine_port'])
    ck('whole private-copy supplier identity', copy['supplier_source'] == fp('references/NormalSixteenNineReturn.lean'))
    for row in copy['copies']:
        ck('exact copied declaration ' + row['name'], source.count(row['text']) == parent_source.count(row['text']) == 1
           and fingerprint(row['text']) == {k: row[k] for k in ['bytes', 'sha256', 'git_blob_sha1', 'mode']})
    ck('five new private proofs only', scope['new_private_proofs'] == 5 and scope['exact_private_copies'] == 5
       and len(re.findall(r'^private theorem ', source, re.M)) == 10)
    ck('whole new generic and helper source retained', source.count(txt('NEW_LEMMAS.lean.txt')) == 1)
    body = txt('ACTUAL_BODY.lean.txt')
    ck('whole actual public proof retained', source.count(body) == 1 and 'refine ⟨current, ?_⟩' in body)
    ck('actual original51 parent application exact', parent_name in body and
       'hUh26 hTh26 hRh26 hU26 hOne hNine' in body)
    ck('actual current rows selected before context pruning', all(s in body for s in [
       'current.2 q30nine u31nine', 'selected_eighteen_row', 'current_nine_port',
       'clear current row31 selected31 row32 selected32 _six _nine']))
    ck('actual low carries derived from exact recurrences', all(s in body for s in [
       'row_low (T U L) 30,t30,tl30', 'row_low (R U L) 30,r30,rl30',
       'row_low (T U L) 31,t31,tl31', 'row_low (R U L) 31,r31,rl31']))
    ck('actual future source index and source receipts exact', 'fourteen_eight_eighteen_excludes_next_nine U L 31' in body
       and 'ql31 b31zero bl31' in body and 'eighteen_small_div _ qb33' in body)
    ck('generic existing supplier called directly', source.count('have forced := future_nine_eighteen_nine_forces_eighteen') == 1)
    ck('both contradictory lowR cases retained', all(s in source for s in [
       'have rlNext : carry (R U L) (i + 3) = 0', 'have rlNext : carry (R U L) (i + 3) = 1',
       'high_one_zero_low_not_eighteen', 'opposite_middle_highs_not_eighteen']))
    ck('no repeated generic or finite research', copy['old_finite_enumeration_reruns'] == copy['generic_future_reproofs']
       == component['finite_enumerations'] == component['generic_future_supplier_reproofs'] == 0)
    refs = obj('REFERENCE_BINDINGS.json')
    ck('actual complete parent publication bound', refs['parent']['commit'] == retention['parent_commit'] ==
       '795fb5306286ec20566128ddfab7f41b0fcf8f1f' and refs['parent']['readback_commit'] ==
       retention['parent_readback'] == '6da666b16a6a45c5d27a05604b915e1b1c854871')
    for file, pin in refs['rows'].items():
        ck('whole current reference ' + file, fp('references/' + file) == pin)
    parent_run = obj('references/PARENT_LEAN_VERIFICATION.json')
    parent_rb = obj('references/PARENT_SOURCE_READBACK.json')
    ck('parent same exact checked source audit object', parent_run['source'] == fp('references/NormalSixteenNineReturn.lean')
       and parent_run['audit'] == fp('references/NormalSixteenNineReturnAudit.lean')
       and parent_run['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT')
    ck('parent complete immutable readback binds source', parent_rb['candidate']['commit'] == refs['parent']['commit']
       and parent_rb['candidate']['packet_tree'] == refs['parent']['packet_tree']
       and parent_rb['source'] == parent_run['source'] and parent_rb['audit'] == parent_run['audit']
       and parent_rb['object'] == parent_run['object'])
    ck('current imported parent object equals saved checked object',
       deps['/workspace/scratch/cap-normal-sixteen-nine-return-0002/NormalSixteenNineReturn.olean'] == parent_run['object']['sha256'])
    supplier = obj('FUTURE_API_BINDING.json')
    published = obj('SUPPLIER_PUBLICATION_BINDINGS.json')
    future_run = obj('references/FUTURE_LEAN_VERIFICATION.json')
    future_rb = obj('references/FUTURE_SOURCE_READBACK.json')
    future_source = txt('references/ComplementaryFutureNineEighteenNine.lean')
    ck('existing complete generic API exact', supplier['complete_header'] == header(future_source, supplier['theorem'])
       and fp('references/ComplementaryFutureNineEighteenNine.lean') == supplier['source'])
    ck('existing expanded supplier audit exact', fp('references/ComplementaryFutureNineEighteenNineAudit.lean') == supplier['audit'])
    ck('whole saved supplier result exact', fp('references/FUTURE_LEAN_VERIFICATION.json') == supplier['saved_result']
       and future_run['status'] == supplier['saved_status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
    ck('existing supplier checked source audit object join', future_run['source'] == supplier['source']
       and future_run['audit'] == supplier['audit'] and future_run['object'] == supplier['object']
       and deps[supplier['object_path']] == supplier['object']['sha256'])
    ck('existing three supplier stages reused without execution', len(future_run['stages']) == 3
       and all(s['returncode'] == 0 and s['timed_out'] is False for s in future_run['stages'])
       and supplier['stage_reexecutions'] == published['old_stage_executions'] == 0)
    ck('supplier actual publication and readback exact', published['candidate'] == future_rb['candidate'] == refs['future_supplier']
       and published['candidate']['commit'] == '70b215a6e9cbea71716d1f46552d29d154a1203d'
       and published['readback']['commit'] == '85b281ab63e1f3b31807748d09e25322ce696748'
       and fp('references/FUTURE_SOURCE_READBACK.json') ==
       {k: published['readback'][k] for k in ['bytes', 'sha256', 'git_blob_sha1', 'mode']})
    for row in published['rows']:
        rr = next(r for r in future_rb['actual_rows'] if r['path'] == row['path'])
        ck('whole supplier actual row ' + row['role'], rr['sha'] == row['git_blob_sha1'] and rr['size'] == row['bytes'])
    ck('exact checked current source audit status', run['status'] == component['status'] ==
       'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and run['source'] == component['source'] == fp(module + '.lean')
       and run['audit'] == component['audit'] == fp(module + 'Audit.lean'))
    ck('strict unchanged isolated resource bounds', run['limits'] ==
       {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864})
    ck('three actual selected processes in order', run['launch_attempts'] == run['native_processes_started'] ==
       len(run['stages']) == 3 and [s['stage'] for s in run['stages']] == ['compile', 'official_replay', 'imported_audit'])
    for stage in run['stages']:
        n = stage['stage']
        ck('current stage PASS within bound ' + n, stage['returncode'] == 0 and stage['timed_out'] is False and 0 < stage['seconds'] < 60)
        ck('whole original stage log ' + n, fp(stage['log']) == stage['log_binding'])
        ck('whole original measured resource receipt ' + n, fp(stage['resource_receipt_file']) == stage['resource_receipt'])
        receipt = obj(stage['resource_receipt_file'])
        ck('measured child resources ' + n, receipt['memory'] == [8589934592, 8589934592]
           and receipt['cpu'] == [60, 60] and receipt['stack'] == [67108864, 67108864] and len(receipt['affinity']) == 1)
        ck('same exact checked object ' + n, stage['object'] == run['object'] == component['object'])
        ck('all input and runtime postchecks ' + n, stage['dependency_objects_unchanged'] is True
           and stage['foundation_unchanged'] is True and stage['runtime_unchanged'] is True)
        if n == 'official_replay':
            ck('official same-module replay command', stage['command'] ==
               ['/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker', module])
        else:
            ck('strict selected Lean command ' + n, stage['command'][1:6] ==
               ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
               and stage['command'][6:] == (['-o', module + '.olean', module + '.lean'] if n == 'compile' else [module + 'Audit.lean']))
    ck('empty official replay log', txt('official_replay.log') == '')
    for log_file, ns, prefix in [('compile.log', module, ''), ('imported_audit.log', module + 'Audit', 'literal_')]:
        patterns = ["'" + re.escape('P196.Research.' + ns + '.' + prefix + theorem) + "'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]\\s*"
                    for theorem in [generic, name]]
        match = re.fullmatch(''.join(patterns), txt(log_file))
        ck('entire two-theorem axiom log ' + log_file, match is not None and 'sorryAx' not in txt(log_file))
        for i, theorem in enumerate([generic, name], 1):
            axioms = {s.strip() for s in match.group(i).split(',')} if match else set()
            ck('only standard axioms ' + log_file + ' ' + theorem,
               axioms == set(run['axioms']) == {'propext', 'Classical.choice', 'Quot.sound'})
    encoding = obj('OBJECT_ENCODING.json')
    pieces, offset = [], 0
    for i, part in enumerate(encoding['parts']):
        text = txt(part['path'])
        data = base64.b64decode(text.rstrip('\n'), validate=True)
        ck('ordered exact object carrier ' + str(i), part['index'] == i and part['offset'] == offset
           and fingerprint(text) == part['encoded'] and fingerprint(data) == part['decoded'])
        pieces.append(data)
        offset += len(data)
    packed = b''.join(pieces)
    raw = gzip.decompress(packed)
    ck('whole gzip carrier exact', fingerprint(packed) == encoding['gzip'])
    ck('whole same checked raw object exact', fingerprint(raw) == encoding['object'] == run['object'])
    ck('physical checked object equals carrier', (packet.parent / (module + '.olean')).read_bytes() == raw)
    ck('exact36 current dependency objects', len(deps) == run['dependency_count'] == component['dependency_count'] == 36)
    for path, sha in deps.items():
        ck('current dependency exact ' + pathlib.Path(path).name,
           hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest() == sha == run['dependency_objects_before'][path]['sha256'])
    env = obj('ENVIRONMENT_BINDING.json')
    ck('existing exact namespace overlay retained', env['overlay_manifest'] == fp('references/NAMESPACE_OVERLAY.json')
       and env['new_environment_objects'] == 0 and env['reuses_existing_exact_two_objects'] is True
       and env['driver'] == fp('verify_three_stages.py') and env['unchanged_strict_limits'] == run['limits'])
    old = 'history/attempt1/'
    failure = obj(old + 'LEAN_VERIFICATION.json')
    fs = failure['stages'][0]
    ck('first actual failed compile retained', failure['status'] == 'FAILED' and
       failure['native_processes_started'] == len(failure['stages']) == 1 and fs['returncode'] == 1 and fs['timed_out'] is False)
    ck('first full source audit log exact', failure['source'] == fp(old + module + '.lean')
       and failure['audit'] == fp(old + module + 'Audit.lean') and fs['log_binding'] == fp(old + 'compile.log'))
    ck('first unused-variable errors not acceptance', 'object' not in failure and 'object' not in fs
       and "unused variable `ht`" in txt(old + 'compile.log') and "unused variable `hr`" in txt(old + 'compile.log'))
    repair = obj('EXACT_ATTEMPT2_REPAIR.json')
    ck('repair exact failed result and log bindings', repair['prior_report'] == fp(old + 'LEAN_VERIFICATION.json')
       and repair['prior_source'] == fp(old + module + '.lean') and repair['prior_log'] == fp(old + 'compile.log')
       and repair['actual_failure'] == fs)
    before = txt(old + module + '.lean')
    forward = before
    for i, op in enumerate(repair['operations']):
        ck('unique exact private-name replacement ' + str(i), forward.count(op['before']) == 1)
        forward = forward.replace(op['before'], op['after'], 1)
    inverse = source
    for i, op in enumerate(reversed(repair['operations'])):
        ck('unique exact private-name inverse ' + str(i), inverse.count(op['after']) == 1)
        inverse = inverse.replace(op['after'], op['before'], 1)
    ck('complete selected source forward and inverse', len(repair['operations']) == 3 and forward == source and inverse == before
       and repair['current_source'] == fp(module + '.lean'))
    ck('public interfaces actual proof audit and driver unchanged', txt(old + module + 'Audit.lean') == audit
       and txt(old + 'PUBLIC_INTERFACES.json') == txt('PUBLIC_INTERFACES.json')
       and txt(old + 'ACTUAL_BODY.lean.txt') == body and txt(old + 'verify_three_stages.py') == txt('verify_three_stages.py'))
    ck('failed and selected dependencies and limits exact', obj(old + 'INPUT_OBJECT_BINDINGS.json') == deps and failure['limits'] == run['limits'])
    ck('honest four current processes', component['selected_component_Lean_processes'] == 3
       and component['total_current_component_Lean_processes'] == 4 and len(component['failed_Lean_attempts']) == 1)
    ck('no full original196 or gate admission claim', component['full_original196_endpoint_compiled'] is False
       and scope['full_original196_endpoint_acceptance'] is False and scope['native_gate_approval'] is False)
    ck('no old suite or provider or workflow execution', component['accepted_pool_change'] == component['native_workflow_calls']
       == component['provider_calls'] == component['old_Lean_or_DATA_suite_reruns'] == scope['old_Lean_reruns'] == 0)
    ck('runtime and global problem qualifications retained', scope['historical_full5145_runtime_equivalence_established'] is False
       and scope['no_realizability_or_branch_exhaustion_claim'] is True and scope['P196'] == component['P196'] == 'UNDECIDED')
    ck('current independent review remains pending', component['independent_review'] is None)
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
