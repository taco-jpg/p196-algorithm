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
    module = 'NormalSixteenNineReturn'
    name = 'same_u26_nine_one_nine_repeated_nine_rows'
    parent_name = 'same_u26_nine_one_nine_next_ancestor'
    source, audit = txt(module + '.lean'), txt(module + 'Audit.lean')
    sh, ah = header(source, name), header(audit, 'literal_' + name)
    parent_source = txt('references/NormalSixteenNextAncestor.lean')
    parent_audit = txt('references/NormalSixteenNextAncestorAudit.lean')
    ph, pal = header(parent_source, parent_name), header(parent_audit, 'literal_' + parent_name)
    original = header(txt('references/UniformNineEntry.lean'), 'same_u26_nine_enters_uniform_phase')
    retention, interfaces = obj('PARENT_CONCLUSION_RETENTION.json'), obj('PUBLIC_INTERFACES.json')
    scope, component = obj('SOURCE_SCOPE.json'), obj('COMPONENT_REPORT.json')
    ck('exact two current imports', re.findall(r'^import .*$', source, re.M) == [
        'import NormalSixteenNextAncestor', 'import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut'])
    ck('same51 source parent and expanded literal arguments', len(argument_names(sh)) == 51 and groups(sh) == groups(ph) == groups(ah))
    ck('exact original49 plus existing hOne hNine', groups(sh)[:len(groups(original))] == groups(original) and
       argument_names(sh)[:-2] == argument_names(original) and argument_names(sh)[-2:] == ['hOne', 'hNine'])
    ck('complete current interface exact', interfaces[name]['header'] == sh and interfaces[name]['literal_audit_header'] == ah and interfaces[name]['argument_names'] == argument_names(sh))
    ck('whole source parent conclusion retained', retention['source_conclusion'] == split(ph)[1] and
       split(sh)[1] == '(\n    ' + split(ph)[1] + ') ∧\n    ' + retention['new_appendix'])
    ck('whole expanded literal parent conclusion retained', retention['literal_conclusion'] == split(pal)[1] and
       split(ah)[1] == '(\n    ' + split(pal)[1] + ') ∧\n    ' + retention['new_literal_appendix'])
    ck('SAME witnesses with existing guards inside conclusion', '(A P U : Nat → Nat)' in sh and '∃' not in retention['new_appendix'] and
       retention['new_appendix'].startswith('(Q U L 30 = 9 → U 31 = 9 →'))
    ck('no additional public hypothesis or room', retention['only_added_hypotheses'] == component['new_public_assumptions'] == scope['new_public_assumptions'] == [] and
       component['new_width_premises'] == scope['new_width_premises'] == 0)
    expected = '''def NineReturnRows (u t r q a b c : Nat) : Prop :=
  (u = 6 ∧ t = 14 ∧ r = 8 ∧ q = 18 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
  (u = 6 ∧ t = 14 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 0)'''
    ck('exact three current correlated rows', source.count(expected) == 1 and component['correlated_rows'] == [[6,14,8,18,1,0,1],[6,14,9,9,1,1,0],[9,9,9,9,0,1,0]])
    row_call = '''NineReturnRows (U 32) (T U L 32) (R U L 32) (Q U L 32)
        (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33))'''
    subst = {'u':'U 32','t':'T U L 32','r':'R U L 32','q':'Q U L 32',
             'a':'carry U (L - 33)','b':'carry (T U L) (L - 33)','c':'carry (R U L) (L - 33)'}
    expanded = re.sub(r'\b(u|t|r|q|a|b|c)\b', lambda m: subst[m.group(0)], expected.split(':=',1)[1].strip())
    literal = retention['new_appendix'].replace(row_call, '(' + expanded + ')')
    for base in [3,5]:
        literal = literal.replace('Matched A V 32 ' + str(base),
            '(A 32 = ' + str(base) + ' + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32))')
    ck('exact new row and matched expansions', literal == retention['new_literal_appendix'])
    ck('all inherited predicates expanded', not any(re.search(r'\b'+x+r'\b',ah) for x in
       ['Matched','CarryTransfer','Frame','NineNextRows','NineReturnRows','EighteenNextRows','SixteenExitRows']))
    ck('explicit lowQ32 one and derived room', 'carry (Q U L) 32 = 1' in retention['new_appendix'] and '34 ≤ V ∧ 36 ≤ L' in retention['new_appendix'])
    ck('same51 direct imported literal application', name+' '+' '.join(argument_names(sh)) in audit)
    ck('no forbidden proof placeholder', not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',source+audit))
    ck('six new scalars plus five exact row copies', scope['new_scalar_proofs'] == 6 and scope['exact_private_row_copies'] == 5 and len(re.findall(r'^private theorem ',source,re.M)) == 11)
    copy = obj('EXACT_PRIVATE_COPIES.json')
    ck('exact five row-copy names', [x['name'] for x in copy['copies']] == ['row_bit','row_low','row_high','row_grow','row_ng'])
    for row in copy['copies']:
        supplier = parent_source if row['name'] != 'row_ng' else txt('references/NormalSixteenNineFilter.lean')
        ck('exact copied private body '+row['name'], source.count(row['text']) == supplier.count(row['text']) == 1 and
           fingerprint(row['text']) == {k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
    body = txt('ACTUAL_BODY.lean.txt')
    ck('complete current public proof present', source.count(body) == 1 and 'refine ⟨current, ?_⟩' in body)
    ck('complete parent context pruned after projections', 'clear current rows31 selected31 normalWhen _alternative' in body)
    ck('actual high and nongrowing equations normalized', all(s in body for s in [
       'have normalized : carry U (L - 32) = (U 32 + carry U (L - 33)) / 10',
       'have normalized : T U L 32 = (U 32 + carry U 32) % 10',
       'have ph32 : carry P (W - 32) = (P 32 + carry P (W - 33)) / 10']))
    ck('SAME P0 derived rather than assumed', 'have p0 : P 0 = 10 := by' in body and 'folded_emission_overflow A V 0' in body and 'hHead' not in argument_names(sh))
    ck('accepted mirror applied at exact current index', 'P U W L 33 hP hU hGrowP hLW.symm' in body and 'pNine pl33 ph33zero' in body)
    ck('specific matched conclusions derived from existing match', 'simpa only [pNine,a31] using match32' in body and 'simpa only [pEleven,a31] using match32' in body)
    ck('no previous finite enumeration or generic reproof', copy['old_finite_enumeration_runs'] == copy['reproven_mirror_tail'] == scope['generic_mirror_tail_reproofs'] == 0)
    refs = obj('REFERENCE_BINDINGS.json')
    ck('unpublished parent identity not invented', refs['parent']['commit'] is None and refs['parent']['readback_commit'] is None and retention['parent_commit'] is None and retention['parent_readback'] is None)
    ck('exact complete parent local seal', refs['parent']['local_packet_tree'] == retention['parent_local_packet_tree'] == '3070bd73372bfddd8560167ad8210a04b9abdc28')
    for file,pin in refs['rows'].items():
        ck('whole current reference '+file,fp('references/'+file)==pin)
    parent_run = obj('references/PARENT_LEAN_VERIFICATION.json')
    ck('checked parent source audit and result exact', parent_run['source'] == fp('references/NormalSixteenNextAncestor.lean') and parent_run['audit'] == fp('references/NormalSixteenNextAncestorAudit.lean') and parent_run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT')
    ck('saved three parent stages reused only', len(parent_run['stages']) == 3 and all(x['returncode']==0 and x['timed_out'] is False for x in parent_run['stages']))
    deps = obj('INPUT_OBJECT_BINDINGS.json')
    ck('exact34 current dependency objects', len(deps) == component['dependency_count'] == 34)
    ck('direct parent object exact saved result', deps['/workspace/scratch/cap-normal-sixteen-next-ancestor-0002/NormalSixteenNextAncestor.olean'] == parent_run['object']['sha256'])
    mirror = obj('MIRROR_API_BINDING.json')
    receipt = obj('references/MIRROR_ACCEPTED_INPUT_RECEIPT.json')
    ck('whole mirror source and complete public API', fp('references/ZeroGapGrowingNineMirrorTailForcesHighCut.lean') == mirror['source'] and header(txt('references/ZeroGapGrowingNineMirrorTailForcesHighCut.lean'),mirror['theorem']) == mirror['complete_header'])
    ck('whole saved actual accepted-input receipt', fp('references/MIRROR_ACCEPTED_INPUT_RECEIPT.json') == mirror['saved_current_input_receipt'] and receipt['status']==mirror['saved_receipt_status'])
    ck('actual mirror object joins accepted input and current dependency', receipt['input_objects'][mirror['existing_accepted_input_key']] == mirror['saved_input_record'] and
       mirror['saved_input_record']['bytes']==mirror['object']['bytes'] and mirror['saved_input_record']['sha256']==mirror['object']['sha256']==deps[mirror['object_path']])
    ck('mirror old source banner explicitly qualified', 'SOURCE_ONLY_NATIVE_PENDING' in mirror['source_banner_qualification'])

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
    failure = obj(old_prefix+'LEAN_VERIFICATION.json')
    fs = failure['stages'][0]
    ck('first actual import failure retained', failure['status']=='FAILED' and failure['native_processes_started']==len(failure['stages'])==1 and fs['returncode']==1 and fs['timed_out'] is False)
    ck('first source audit and log exact', failure['source']==fp(old_prefix+module+'.lean') and failure['audit']==fp(old_prefix+module+'Audit.lean') and fs['log_binding']==fp(old_prefix+'compile.log'))
    ck('failed import stopped before a new proof object', 'object' not in failure and 'object' not in fs and 'does not exist' in txt(old_prefix+'compile.log') and 'ZeroGapGrowingNineMirrorTailForcesHighCut.olean' in txt(old_prefix+'compile.log'))
    repair = obj('EXACT_ATTEMPT2_REPAIR.json')
    ck('repair binds actual failed report and log', repair['prior_report']==fp(old_prefix+'LEAN_VERIFICATION.json') and repair['prior_log']==fp(old_prefix+'compile.log') and repair['prior_native_processes']==1)
    ck('source audit proof bytes unchanged by path repair', txt(old_prefix+module+'.lean')==source and txt(old_prefix+module+'Audit.lean')==audit and txt(old_prefix+'ACTUAL_BODY.lean.txt')==body and repair['source_unchanged'] is True and repair['audit_unchanged'] is True)
    before,after=txt(old_prefix+'verify_three_stages.py'),txt('verify_three_stages.py')
    op=repair['changes'][0]
    ck('sole exact driver path replacement', len(repair['changes'])==1 and before.count(op['before'])==after.count(op['after'])==1 and before.replace(op['before'],op['after'],1)==after)
    ck('full inverse driver image', after.replace(op['after'],op['before'],1)==before and fp(old_prefix+'verify_three_stages.py')==repair['old_driver'] and fp('verify_three_stages.py')==repair['new_driver'])
    overlay=obj('NAMESPACE_OVERLAY.json')
    ck('two exact existing namespace objects only', overlay['logical_new_inputs']==0 and overlay['original_object_mutation'] is False and len(overlay['rows'])==2)
    for row in overlay['rows']:
        ck('whole overlay object '+pathlib.Path(row['source']).name, fingerprint(pathlib.Path(row['source']).read_bytes())==fingerprint(pathlib.Path(row['overlay']).read_bytes())==row['binding'])
        osmod=__import__('os')
        a,b=osmod.stat(row['source']),osmod.stat(row['overlay'])
        ck('same retained hardlink '+pathlib.Path(row['source']).name,row['same_device_inode'] is True and (a.st_dev,a.st_ino)==(b.st_dev,b.st_ino))
    ck('unchanged logical dependencies and strict limits',obj(old_prefix+'INPUT_OBJECT_BINDINGS.json')==deps and failure['limits']==run['limits'])
    ck('all four actual processes accounted',component['selected_component_Lean_processes']==3 and component['total_current_component_Lean_processes']==4 and len(component['failed_Lean_attempts'])==1)
    ck('no full original196 or gate admission claim',component['full_original196_endpoint_compiled'] is False and scope['full_original196_endpoint_acceptance'] is False and scope['native_gate_approval'] is False)
    ck('no prior suite native workflow or provider actions',component['accepted_pool_change']==component['native_workflow_calls']==component['provider_calls']==component['old_finite_enumeration_reruns']==scope['old_Lean_reruns']==0)
    ck('no unestablished global runtime or realizability claim',scope['historical_full5145_runtime_equivalence_established'] is False and scope['no_realizability_or_branch_exhaustion_claim'] is True and scope['P196']==component['P196']=='UNDECIDED')
    ck('pending independent review explicit',component['independent_review'] is None)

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
