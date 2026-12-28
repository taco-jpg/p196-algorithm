import hashlib
import json
import pathlib
import re
import sys


def fingerprint(data):
    if isinstance(data, str):
        data = data.encode('utf-8')
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mode': '100644'}


def declarations(source):
    matches = list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)', source))
    return [(m.group(1), source[m.start():matches[i + 1].start() if i + 1 < len(matches) else len(source)])
            for i, m in enumerate(matches)]


def telescope(declaration):
    s = declaration.split('\n', 1)[1]
    groups, names, pos = [], [], 0
    while True:
        while pos < len(s) and s[pos].isspace():
            pos += 1
        if s[pos] != '(':
            break
        start, depth = pos, 0
        while pos < len(s):
            if s[pos] == '(':
                depth += 1
            elif s[pos] == ')':
                depth -= 1
                if depth == 0:
                    pos += 1
                    break
            pos += 1
        group = s[start:pos]
        groups.append(group)
        names.extend(group[1:-1].split(':', 1)[0].split())
    return groups, names, s[pos:]


def verify(packet):
    packet = pathlib.Path(packet)
    rows = []
    def check(name, condition, evidence=None):
        row = {'check': name, 'pass': bool(condition)}
        if evidence is not None:
            row['evidence'] = evidence
        rows.append(row)
    def txt(path):
        return (packet / path).read_text()
    def obj(path):
        return json.loads(txt(path))
    def fp(path):
        return fingerprint((packet / path).read_bytes())
    def core(pin):
        return {k: pin[k] for k in ('bytes', 'sha256', 'git_blob_sha1', 'mode')}
    def norm(s):
        return ' '.join(s.split())

    custody = obj('INPUT_CUSTODY.json')
    cached = obj('CACHED_ROOT_READBACK.json')
    candidate = custody['candidate']
    expected_commit = '3a5a5929db64ee3f3cbac504014bbeacda2aa9c7'
    expected_tree = 'b367af448ae1bdbf2f563329d06a7d63bd546c3b'
    expected_parent = 'e2c6040ac0d3c082e208e3f45637de2ce5cb7174'
    manifest = obj('CANDIDATE_MANIFEST.json')
    publication = cached['publication']
    check('exact four-key current candidate', set(candidate) == {'commit', 'root', 'packet_tree', 'whole_tree'})
    check('actual current commit and tree', candidate['commit'] == expected_commit and candidate['whole_tree'] == expected_tree)
    check('cached Root completed readback status', cached['status'] == 'PASS_ROOT_WHOLE_PUBLICATION_READBACK')
    check('independently fetched raw commit equals cached raw receipt', custody['reviewer_fetched_raw_commit'] == cached['raw_commit'])
    check('raw current commit and tree exact', cached['raw_commit']['sha'] == expected_commit and cached['raw_commit']['tree']['sha'] == expected_tree)
    check('raw sole parent is actual failed full consumer', [x['sha'] for x in cached['raw_commit']['parents']] == [expected_parent])
    check('cached publication identity', publication['commit'] == expected_commit and publication['tree'] == expected_tree and
          publication['parent'] == expected_parent and publication['additional_parents'] == [] and publication['root'] == candidate['root'])
    check('no reference mutation in source publication', publication['ref_mutations'] == cached['ref_mutations'] == 0)
    check('exact eight current local bodies', len(manifest) == 8 and set(manifest) ==
          {p.name for p in (packet / 'candidate').iterdir() if p.is_file()})
    readbacks = {r['path']: r for r in cached['readbacks']}
    check('all eight whole cached Git bodies complete', len(readbacks) == 8 and set(readbacks) == set(manifest))
    delta = cached['exact_delta']
    check('actual exact commit delta', delta['base'] == expected_parent and delta['head'] == expected_commit and
          delta['status'] == 'ahead' and delta['ahead_by'] == delta['total_commits'] == 1 and delta['behind_by'] == 0)
    check('all eight isolated-root additions', len(delta['files']) == 8 and
          {r['filename'] for r in delta['files']} == {candidate['root'] + '/' + n for n in manifest} and
          all(r['status'] == 'added' and r['deletions'] == 0 for r in delta['files']))
    tree_body = b''
    for name in sorted(manifest):
        pin = manifest[name]
        check('whole current body ' + name, fp('candidate/' + name) == pin)
        rb = readbacks[name]
        check('cached whole Git identity ' + name, rb['whole_exact'] is True and
              {k: rb[k] for k in ('bytes', 'sha256', 'git_blob_sha1')} ==
              {k: pin[k] for k in ('bytes', 'sha256', 'git_blob_sha1')} and publication['blobs'][name] == pin['git_blob_sha1'])
        tree_body += b'100644 ' + name.encode() + b'\0' + bytes.fromhex(pin['git_blob_sha1'])
    packet_sha = hashlib.sha1(b'tree ' + str(len(tree_body)).encode() + b'\0' + tree_body).hexdigest()
    check('complete reconstructed packet tree', packet_sha == candidate['packet_tree'] == '3b138cd725eb5cc900aef6f3acf6005cde0dff61')
    check('cached reuse is disclosed, not claimed as new remote reads', custody['local_current_full_body_reads'] == 8 and
          custody['current_reviewer_git_whole_body_reads'] == 0 and custody['current_root_whole_git_body_readbacks_reused'] == 8)

    prior = obj('prior/INDEPENDENT_SOURCE_REVIEW.json')
    prior_rb = obj('prior/SOURCE_READBACK.json')
    check('exact genuine prior private15 receipt', fp('prior/INDEPENDENT_SOURCE_REVIEW.json') ==
          {'bytes': 74816, 'sha256': '89c084d7421e60103b59b9243c9e160d5a970d59ba54dea3cdc14268756c99cb',
           'git_blob_sha1': '0bf71ef2a9e173789a7df15870d48ec0297a4cd5', 'mode': '100644'})
    check('exact complete genuine prior readback', fp('prior/SOURCE_READBACK.json') ==
          {'bytes': 92586, 'sha256': '9fef75cf6b59913dde22f39bf22b6c4d2e1593cd90dd668f8c53be5c45233d89',
           'git_blob_sha1': '265eee549a13b9e0cdab704a9060a8fed9b2a624', 'mode': '100644'})
    check('prior review commit and main pin exact', prior_rb['review']['commit'] == custody['prior_source_review']['commit'] and
          core(prior_rb['review']['main']) == fp('prior/INDEPENDENT_SOURCE_REVIEW.json'))
    check('prior source-only status retained', prior['status'] == 'PASS_UNCOMPILED' and prior['compiled'] is False and
          prior['native_acceptance'] is False and prior['control_approval'] is False and prior['new_object'] is None)
    check('prior 355 checks reused without rerun', prior['static_verification']['check_count'] == 355 and prior['static_verification']['failed'] == 0)

    old = txt('candidate/FULL_SOURCE_BEFORE.lean.txt')
    new = txt('candidate/FULL_SOURCE_REPAIRED.lean.txt')
    before = txt('candidate/PRIVATE14_BEFORE.lean.txt')
    after = txt('candidate/PRIVATE14_AFTER.lean.txt')
    audit = txt('candidate/FULL_AUDIT_UNCHANGED.lean.txt')
    scope = obj('candidate/REPAIR_SCOPE.json')
    operations = obj('candidate/EXACT_REPLACEMENTS.json')
    check('full predecessor equals genuinely reviewed private15 source', fp('candidate/FULL_SOURCE_BEFORE.lean.txt') == core(prior['source']))
    check('full literal audit equals genuinely reviewed audit', fp('candidate/FULL_AUDIT_UNCHANGED.lean.txt') == core(prior['audit']))
    check('exactly two bounded replacements', len(operations) == 2)
    forward = old
    private_forward = before
    for i, op in enumerate(operations, 1):
        check('unique full old span ' + str(i), forward.count(op['old']) == 1)
        check('unique private old span ' + str(i), private_forward.count(op['old']) == 1)
        forward = forward.replace(op['old'], op['new'], 1)
        private_forward = private_forward.replace(op['old'], op['new'], 1)
    check('exact complete two-operation forward image', forward == new and private_forward == after)
    inverse = new
    for i, op in reversed(list(enumerate(operations, 1))):
        check('unique full new inverse span ' + str(i), inverse.count(op['new']) == 1)
        inverse = inverse.replace(op['new'], op['old'], 1)
    check('exact whole-source inverse', inverse == old)
    check('exact private span inclusion', old.count(before) == new.count(after) == 1)
    old_pos, new_pos = old.index(before), new.index(after)
    check('entire prefix and suffix outside private14 unchanged', old_pos == new_pos and
          old[:old_pos] == new[:new_pos] and old[old_pos + len(before):] == new[new_pos + len(after):])
    check('complete private14 header unchanged', before.split(':= by', 1)[0] == after.split(':= by', 1)[0])
    ds0, ds1 = declarations(old), declarations(new)
    check('all 16 declaration names exact', len(ds0) == len(ds1) == 16 and [x[0] for x in ds0] == [x[0] for x in ds1])
    for i, ((name, old_decl), (_, new_decl)) in enumerate(zip(ds0, ds1), 1):
        check('unchanged full header ' + name, old_decl.split(':=', 1)[0] == new_decl.split(':=', 1)[0])
        check('exact declaration change scope ' + name, (old_decl != new_decl) == (i == 14))
        check('author scope binding ' + name, scope['declarations'][i - 1] ==
              {'index': i, 'name': name, 'header_unchanged': True, 'whole_declaration_unchanged': i != 14})
    check('only actual private14 changes', ds1[13][0] == 'future_twelve_next_exclusions')
    check('checked private15 retained exactly', ds1[14][0] == 'eleven_twelve_next_scalar' and ds1[14] == ds0[14])
    check('all imports and options exact', re.findall(r'^(?:import|set_option).*$', old, re.M) == re.findall(r'^(?:import|set_option).*$', new, re.M))
    check('no trusted placeholder or new axiom', not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', new))
    pg, pn, _ = telescope(after.split(':= by', 1)[0])
    check('exact 13 private14 arguments', pn == ['q', 'L', 'hq', 'hB', 'hL', 'hg', 'hB0', 'hC0', 'hsmall', 'h17', 'h18', 'h19', 'h20'])
    check('all private14 argument declarations retained', pg == telescope(before.split(':= by', 1)[0])[0])
    public = ds1[-1][1]
    full_type = public.split(':= by', 1)[0].split('\n', 1)[1].rstrip()
    literal_type = audit[audit.index('\nexample\n') + len('\nexample\n'):].split(':= by', 1)[0].rstrip()
    check('whole public suffix exact', public == ds0[-1][1] == txt('candidate/FULL_PUBLIC_SUFFIX_UNCHANGED.lean.txt'))
    check('complete source type equals genuine full type', full_type == prior['complete_source_type'] == prior['full_type'])
    check('complete expanded literal type equals genuine full audit type', literal_type == prior['complete_literal_audit_type'] == prior['full_literal_type'])
    public_header = public.split(':= by', 1)[0]
    audit_header = 'example\n' + literal_type
    sg, sn, conclusion = telescope(public_header)
    ag, an, audit_conclusion = telescope(audit_header)
    check('all 17 original arguments unchanged', sn == an == ['t', 'ht', 'd', 'L', 'hcan', 'hL', 'hcU', 'hcT', 'hcR', 'hQ', 'hg', 'h0', 'h1', 'h2', 'hpal', 'hQone', 'hUthree'])
    check('all 14 original premise names unchanged', len([n for n in sn if n not in ('t', 'd', 'L')]) == 14)
    check('complete source and literal telescopes exact', sg == ag and full_type[:full_type.index(' :\n    columnSum d L 4 = 9')] == prior['public_telescope'])
    initial = ': columnSum d L 4 = 9 → columnSum d L 5 = 8 → columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →'
    check('all five original conclusion implications exact', norm(conclusion).startswith(initial) and norm(audit_conclusion).startswith(initial))
    check('expanded audit retains no abbreviated four row predicates', not any(re.search(r'\b' + n + r'\b', literal_type)
          for n in ('NineteenSupport', 'NinePlateau', 'TwentiethMiddleRows', 'ElevenTwelveNextRows')))
    check('audit applies original endpoint with every argument', 't ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in audit)

    high = dict(ds1)['row_high'].split(':= by', 1)[0]
    ng = dict(ds1)['row_ng'].split(':= by', 1)[0]
    middle = dict(ds1)['future_middle_data'].split(':= by', 1)[0]
    check('actual row_high API uses successor reflected index', 'carry X (N - i) = (X i + carry X (N - (i + 1))) / 10' in high)
    check('first insertion uses exact typed reflected equality', operations[0]['new'] ==
          '    have hr : carry q (L - 20) = (q 20 + carry q (L - 21)) / 10 :=\n      row_high q L 20 hq (by omega)')
    check('first normalized numeric index is definitionally the same numeral', 20 + 1 == 21)
    check('first obligation retains matching bit and value facts', 'have hb := qbit 21\n    rw [h20] at hr\n    omega' in after and '(h20 : q 20 = 12)' in after)
    check('actual row_ng API uses same nextColumns and successor reflected index',
          'nextColumns X N i = (X i + carry X i) % 10 +' in ng and '(X i + carry X (N - (i + 1))) % 10' in ng)
    check('existing B and C let definitions retained', 'let B := nextColumns q L\n  let C := nextColumns B (L + 1)' in after)
    check('existing provider supplies exact lower carry one', 'carry B 19 = 1 ∧ carry B 20 = 1' in middle)
    check('unchanged destructuring selects carry B20 into bl20', 'ql20, _b18, _b19, _bl19, bl20, _cl19, cl20,' in after)
    check('second insertion fully types let aliases and both indices before rewriting', operations[1]['new'] ==
          '      have normalized : C 20 = (B 20 + carry B 20) % 10 +\n          (B 20 + carry B ((L + 1) - 21)) % 10 :=\n        row_ng B (L + 1) 20 hB (by omega) hB0\n      rw [bl20] at normalized\n      exact normalized')
    check('typed normalized equality has the existing target after known carry rewrite',
          'have he : C 20 = (B 20 + 1) % 10 +\n        (B 20 + carry B ((L + 1) - 21)) % 10 := by' in after)
    check('downstream exact scalar invocation unchanged', before[before.index('  exact future_twelve_next_scalar'):] == after[after.index('  exact future_twelve_next_scalar'):])

    failure_manifest = obj('FAILURE_MANIFEST.json')
    for name, pin in failure_manifest.items():
        check('whole saved failure input ' + name, fp('failure/' + name) == pin)
    run = obj('failure/RUN.json')
    failure = obj('failure/FAILURE_SCOPE.json')
    log = txt('failure/compile.log')
    measured = obj('failure/compile.resource.json')
    stage = run['stages'][0]
    check('saved actual failed source exact', run['source'] == fp('candidate/FULL_SOURCE_BEFORE.lean.txt') and run['audit'] == fp('candidate/FULL_AUDIT_UNCHANGED.lean.txt'))
    check('actual full failure binds prior candidate and genuine review', run['candidate'] == scope['prior_source'] == prior['candidate']['commit'] and
          run['genuine_source_review']['commit'] == custody['prior_source_review']['commit'])
    check('actual failure commit is current sole parent', scope['actual_failed_full_run'] == custody['failure']['commit'] == expected_parent)
    check('one failed compile only', run['status'] == 'FAILED_COMPILE' and len(run['stages']) == 1 and stage['stage'] == 'compile' and stage['returncode'] == 1)
    check('actual failure was not timeout', stage['timed_out'] is False and stage['seconds'] == scope['actual_failure_seconds'] == failure['actual_seconds'] == 71.74503362700125)
    check('exact actual compiler log and resource hashes', stage['log'] == fp('failure/compile.log') and stage['resource'] == fp('failure/compile.resource.json'))
    locations = [(int(a), int(b)) for a, b in re.findall(r'\.lean:(\d+):(\d+): error:', log)]
    check('exact two actual error coordinates', locations == [(481, 4), (494, 6)] and scope['actual_failure_lines'] == failure['actual_error_lines'] == [481, 494])
    lines = old.splitlines()
    check('actual first error maps to old private14 omega', lines[480] == '    omega' and old_pos <= sum(len(x) + 1 for x in lines[:480]) < old_pos + len(before))
    check('actual second error maps to replaced old simpa', lines[493] == operations[1]['old'])
    check('actual first error exposes the two syntactically distinct carry atoms',
          'd := ↑(carry q (L - (20 + 1)))' in log and 'e := ↑(carry q (L - 21))' in log)
    check('actual second error exposes lower carry and let-alias normalization',
          'nextColumns B (L + 1) 20 = (B 20 + carry B 20) % 10' in log and
          'C 20 = (B 20 + 1) % 10' in log)
    check('failed elaboration sorryAx is rejected', 'sorryAx' in log and failure['printed_sorryAx_rejected'] is True)
    check('failure has no object, replay, or audit', failure['object_count'] == 0 and failure['official_replay_started'] is False and failure['literal_audit_started'] is False)
    check('saved one-process counters retained', run['launch_attempts'] == run['processes_started'] == 1 and run['provider_calls'] == run['old_original_requests'] == run['accepted_dependency_rebuilds'] == 0)
    limits = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
    check('same strict full-consumer limits retained', run['limits'] == limits and measured['memory'] == [8589934592, 8589934592] and
          measured['cpu'] == [1200, 1200] and measured['stack'] == [67108864, 67108864] and len(measured['affinity']) == 1 and measured['stdout_regular_append'] is True)
    expected_inputs = {'original_accepted': 63, 'checked_new_predecessors': 1, 'standard_objects': 1471, 'runtime_components': 5, 'full5145_equivalence': False}
    check('saved postcheck scope honest and exact', run['input_scope'] == stage['postcheck'] == failure['accepted_and_runtime_postcheck'] == expected_inputs)
    check('current source remains uncompiled with no new execution', scope['status'] == 'SOURCE_ONLY_EXACT_PRIVATE14_NORMALIZATION_REPAIR' and scope['new_native_processes'] == 0 and scope['full_consumer_compiled'] is False)
    check('all author full-body scope assertions exact', scope['all16_headers_unchanged'] is True and scope['other15_declarations_unchanged'] is True and
          scope['checked_private15_body_unchanged'] is True and scope['whole_public_suffix_unchanged'] is True and scope['complete_original17_binders14_premises5_implications_unchanged'] is True)
    for key, path in [('before_source', 'FULL_SOURCE_BEFORE.lean.txt'), ('after_source', 'FULL_SOURCE_REPAIRED.lean.txt'), ('full_audit', 'FULL_AUDIT_UNCHANGED.lean.txt')]:
        check('current author full fingerprint ' + key, scope[key] == fp('candidate/' + path))
    check('no candidate correction or P196 resolution claimed', scope['source_correction_requests'] == [] and scope['P196'] == run['P196'] == failure['P196'] == 'UNDECIDED')
    return {'schema': 1, 'status': 'PASS' if all(r['pass'] for r in rows) else 'FAIL', 'check_count': len(rows),
            'failed': sum(not r['pass'] for r in rows), 'checks': rows,
            'execution_counters': {'data_checker_executions': 1, 'historical_suites': 0, 'finite_enumerations': 0,
                                   'lean': 0, 'official_replay': 0, 'native': 0, 'provider_originals': 0}}


if __name__ == '__main__':
    result = verify(sys.argv[1])
    target = pathlib.Path(sys.argv[2])
    with target.open('x') as f:
        json.dump(result, f, indent=2)
        f.write('\n')
    print(json.dumps({'status': result['status'], 'checks': result['check_count'], 'failed': result['failed'],
                      'failed_records': [r for r in result['checks'] if not r['pass']]}))
