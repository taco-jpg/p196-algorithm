import ast
import base64
import gzip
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


def verify(packet):
    packet = pathlib.Path(packet)
    c = packet / 'candidate'
    git = json.loads((packet / 'AUTHENTICATED_GIT_INPUTS.json').read_text())
    rows = []
    def check(name, condition, evidence=None):
        row = {'check': name, 'pass': bool(condition)}
        if evidence is not None:
            row['evidence'] = evidence
        rows.append(row)
    def txt(path):
        return (c / path).read_text()
    def obj(path):
        return json.loads(txt(path))
    def fp(path):
        return fingerprint((c / path).read_bytes())
    def norm(s):
        return ' '.join(s.split())
    def declarations(s):
        matches = list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)', s))
        return [(m.group(1), s[m.start():matches[i + 1].start() if i + 1 < len(matches) else len(s)])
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

    candidate = git['candidate']
    raw = git['raw_commit']
    manifest = git['manifest']
    check('exact candidate commit', candidate['commit'] == 'b5f25d9e0a28d156dd9b32b2815ddd6f5b33a424')
    check('raw commit tree', raw['tree']['sha'] == candidate['whole_tree'])
    check('two actual raw parents retained', [x['sha'] for x in raw['parents']] ==
          ['f5faff70e010348dd5ca581bf24ea1abdcd94cda', '33a40f0d6e29e30468052e870c3408e3ef05fc3d'])
    check('actual packet not truncated', git['actual_packet']['truncated'] is False)
    check('actual packet identity', git['actual_packet']['sha'] == candidate['packet_tree'])
    leaves = {x['path']: x for x in git['actual_packet']['tree'] if x['type'] == 'blob'}
    check('complete 75 candidate leaves', len(manifest) == len(leaves) == len(git['whole_reads']) == 75)
    check('no local candidate omissions or additions', set(leaves) ==
          {str(p.relative_to(c)) for p in c.rglob('*') if p.is_file()})
    diff = {x['filename']: x for x in git['actual_diff']}
    check('exact 75 isolated-root additions', len(diff) == 75 and all(
          x['status'] == 'added' and n.startswith(candidate['root'] + '/') for n, x in diff.items()))
    for row in manifest:
        n = row['path']
        expected = {k: row[k] for k in ('bytes', 'sha256', 'git_blob_sha1', 'mode')}
        check('whole current body ' + n, fp(n) == expected)
        leaf = leaves[n]
        check('actual Git leaf and addition ' + n,
              leaf['sha'] == row['git_blob_sha1'] and leaf['size'] == row['bytes'] and
              leaf['mode'] == row['mode'] and diff[candidate['root'] + '/' + n]['sha'] == row['git_blob_sha1'])
    chain = candidate['whole_tree']
    for row in git['path_spine']:
        check('actual path spine ' + row['segment'], row['parent_tree'] == chain and
              row['actual_entry']['path'] == row['segment'] and row['actual_entry']['type'] == 'tree' and
              row['actual_entry']['sha'] == row['child_tree'])
        chain = row['child_tree']
    check('path spine reaches exact packet', chain == candidate['packet_tree'])
    for original in git['original_whole_reads']:
        check('actual original source coordinate ' + original['matched_current_carrier'],
              original['commit'] == '33a40f0d6e29e30468052e870c3408e3ef05fc3d' and
              fp(original['matched_current_carrier']) == {k: original[k] for k in ('bytes', 'sha256', 'git_blob_sha1', 'mode')})

    old, new = txt('FULL_SOURCE_ORIGINAL.lean.txt'), txt('FULL_SOURCE_REPAIRED.lean.txt')
    old_decl = txt('ORIGINAL_DECLARATION.lean.txt').rstrip()
    new_decl = txt('REPAIRED_DECLARATION.lean.txt').rstrip()
    audit, scope = txt('FULL_AUDIT_UNCHANGED.lean.txt'), obj('REPAIR_SCOPE.json')
    check('unique original complete private declaration', old.count(old_decl) == 1)
    check('unique current complete private declaration', new.count(new_decl) == 1)
    check('whole exact forward replacement', old.replace(old_decl, new_decl, 1) == new)
    check('whole exact inverse replacement', new.replace(new_decl, old_decl, 1) == old)
    check('complete private header byte exact', old_decl.split(':= by', 1)[0] == new_decl.split(':= by', 1)[0])
    check('imports byte exact', re.findall(r'^import .*$', old, re.M) == re.findall(r'^import .*$', new, re.M))
    ds0, ds1 = declarations(old), declarations(new)
    check('all 16 declaration names exact', len(ds0) == len(ds1) == 16 and [x[0] for x in ds0] == [x[0] for x in ds1])
    for i, ((name, before), (name2, after)) in enumerate(zip(ds0, ds1), 1):
        check('complete header ' + name, before.split(':=', 1)[0] == after.split(':=', 1)[0])
        check('declared change boundary ' + name, (before != after) == (i == 15))
        check('scope declaration binding ' + name, scope['declarations'][i - 1] ==
              {'index': i, 'name': name, 'header_unchanged': True, 'whole_declaration_unchanged': i != 15})
    check('only private15 changes', ds1[14][0] == 'eleven_twelve_next_scalar')
    public_at, current_at = old.index('theorem actual196_'), new.index('theorem actual196_')
    check('whole public suffix exact', old[public_at:] == new[current_at:] == txt('FULL_PUBLIC_SUFFIX_UNCHANGED.lean.txt'))
    public = new[current_at:]
    public_header = public.split(':= by', 1)[0]
    audit_example = audit[audit.index('\nexample\n') + 1:]
    audit_header = audit_example.split(':= by', 1)[0]
    pg, pn, pc = telescope(public_header)
    ag, an, ac = telescope(audit_header)
    expected_original_names = ['t', 'ht', 'd', 'L', 'hcan', 'hL', 'hcU', 'hcT', 'hcR', 'hQ', 'hg', 'h0', 'h1', 'h2', 'hpal', 'hQone', 'hUthree']
    check('original 17 argument names', pn == an == expected_original_names)
    check('original 14 premise names', len([x for x in pn if x not in ('t', 'd', 'L')]) == 14)
    check('literal public telescope exact', pg == ag)
    initial = ': columnSum d L 4 = 9 → columnSum d L 5 = 8 → columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →'
    check('all five original implication premises', norm(pc).startswith(initial) and norm(ac).startswith(initial))
    check('complete expanded audit retains no four abbreviated predicates', not any(
          re.search(r'\b' + x + r'\b', audit_header) for x in ('NineteenSupport', 'NinePlateau', 'TwentiethMiddleRows', 'ElevenTwelveNextRows')))
    check('original public audit direct endpoint application',
          't ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in audit)
    for key, path in [('original_source', 'FULL_SOURCE_ORIGINAL.lean.txt'),
                      ('repaired_full_source', 'FULL_SOURCE_REPAIRED.lean.txt'),
                      ('unchanged_full_audit', 'FULL_AUDIT_UNCHANGED.lean.txt'),
                      ('isolated_source', 'ForwardNextScalarIsolated.lean'),
                      ('isolated_audit', 'ForwardNextScalarIsolatedAudit.lean')]:
        check('scope whole fingerprint ' + key, scope[key] == fp(path))

    isolated, literal = txt('ForwardNextScalarIsolated.lean'), txt('ForwardNextScalarIsolatedAudit.lean')
    definition = ds1[0][1].rstrip()
    check('same exact ten-row definition in isolated source', definition in isolated)
    selected = new_decl.replace('private theorem eleven_twelve_next_scalar', 'theorem forward_next_scalar', 1)
    check('same complete selected proof in isolated source', isolated.count(selected) == 1)
    isolated_header = selected.split(':= by', 1)[0]
    literal_decl = literal[literal.index('theorem literal_forward_next_scalar'):].split(':=', 1)[0]
    ig, inn, _ = telescope(isolated_header)
    lg, ln, _ = telescope(literal_decl)
    expected_scalar_names = ['x', 'v', 'w', 'q', 'a', 'b', 'c', 'hxlo', 'hxhi', 'ha', 'hb', 'hc', 'hu', 'ht', 'hr', 'hv', 'hw', 'hq', 'hFuture']
    check('exact 19 scalar arguments', inn == ln == expected_scalar_names)
    check('literal scalar hypotheses exact', ig == lg)
    expanded = re.sub(r'\bu\b', 'x', definition.split(':=', 1)[1].strip())
    expected_literal = isolated_header.replace('theorem forward_next_scalar', 'theorem literal_forward_next_scalar', 1).replace(
        'ElevenTwelveNextRows x v w q a b c', '(' + expanded + ')')
    check('full literal scalar expansion exact', norm(literal_decl) == norm(expected_literal))
    check('direct literal application all 19 arguments', 'forward_next_scalar ' + ' '.join(expected_scalar_names) in literal)
    body = new_decl.split(':= by', 1)[1]
    check('x bound isolates unrelated quotient and output context', 'clear hb hc ht hr hv hw hq hFuture\n    omega' in body)
    check('a bit bound isolated', 'clear hxlo hxhi hb hc hu ht hr hv hw hq hFuture hx\n    omega' in body)
    check('b bit bound isolated', 'clear hxlo hxhi ha hc hu ht hr hv hw hq hFuture hx hA\n    omega' in body)
    check('c bit bound isolated', 'clear hxlo hxhi ha hb hu ht hr hv hw hq hFuture hx hA hB\n    omega' in body)
    ground = body[body.index('  rcases hx'):]
    check('complete eight x cases then all three binary cases', ground.count('rfl') == 14)
    check('ground proof uses selected ordinary simp only',
          ground.endswith('subst v w q <;> simp [ElevenTwelveNextRows] at hu ht hr hFuture ⊢') and
          'omega' not in ground and 'simp_all' not in body)
    check('no added trusted placeholder or tactic', not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', new + isolated + literal))

    report, encoding = obj('LEAN_VERIFICATION.json'), obj('OBJECT_ENCODING.json')
    check('three-stage saved success status', report['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT')
    check('source and audit bound to actual selected bytes', report['source'] == fp('ForwardNextScalarIsolated.lean') and report['audit'] == fp('ForwardNextScalarIsolatedAudit.lean'))
    limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
    check('unchanged strict isolated resource limits', report['limits'] == limits)
    check('no extra dependency objects', report['dependency_count'] == 0 and report['dependency_objects_before'] == obj('INPUT_OBJECT_BINDINGS.json') == {})
    check('exactly three successful processes', report['launch_attempts'] == report['native_processes_started'] == len(report['stages']) == 3)
    expected_stages = ['compile', 'official_replay', 'imported_audit']
    check('ordered actual stage names', [x['stage'] for x in report['stages']] == expected_stages)
    for stage in report['stages']:
        n = stage['stage']
        check('successful saved stage ' + n, stage['returncode'] == 0 and stage['timed_out'] is False and 0 < stage['seconds'] < 60)
        check('whole actual log ' + n, stage['log_binding'] == fp(stage['log']))
        check('whole measured receipt ' + n, stage['resource_receipt'] == fp(stage['resource_receipt_file']))
        measured = obj(stage['resource_receipt_file'])
        check('actual child limits ' + n, measured['schema'] == 'P196_ISOLATED_COMPONENT_LIMITS_V1' and
              measured['memory'] == [8589934592, 8589934592] and measured['cpu'] == [60, 60] and
              measured['stack'] == [67108864, 67108864] and len(measured['affinity']) == 1)
        check('same object all stages ' + n, stage['object'] == report['object'] == scope['isolated_object'])
        check('saved unchanged dependency postchecks ' + n, stage['dependency_objects_unchanged'] is True and
              stage['foundation_unchanged'] is True and stage['runtime_unchanged'] is True)
        command = stage['command']
        if n == 'official_replay':
            check('official same module replay command', command == ['/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker', 'ForwardNextScalarIsolated'])
        else:
            check('Lean strict command flags ' + n, command[1:6] == ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false'])
            check('exact current stage target ' + n, command[6:] == (['-o', 'ForwardNextScalarIsolated.olean', 'ForwardNextScalarIsolated.lean'] if n == 'compile' else ['ForwardNextScalarIsolatedAudit.lean']))
    check('official replay empty payload', txt('official_replay.log') == '')
    for path, theorem in [('compile.log', 'P196.Research.ForwardNextScalarIsolated.forward_next_scalar'),
                          ('imported_audit.log', 'P196.Research.ForwardNextScalarIsolatedAudit.literal_forward_next_scalar')]:
        check('whole exact axiom report ' + path, txt(path) == "'" + theorem + "' depends on axioms: [propext, Quot.sound]\n")
    check('reported exact two axioms', report['axioms'] == scope['selected_axioms'] == ['Quot.sound', 'propext'])
    check('scope stages are actual selected report', scope['selected_actual_stages'] == report['stages'])
    check('ordered one-part carrier', encoding['codec'] == 'gzip-mtime0-base64-segments' and [x['path'] for x in encoding['parts']] == ['object_segments/part-0000.txt'])
    pieces = []
    for part in encoding['parts']:
        text = txt(part['path'])
        check('whole object carrier text ' + part['path'], fingerprint(text) == part['text'])
        piece = base64.b64decode(text.rstrip('\n'), validate=True)
        check('decoded compressed carrier ' + part['path'], fingerprint(piece) == part['decoded'])
        pieces.append(piece)
    compressed = b''.join(pieces)
    check('complete compressed identity', fingerprint(compressed) == encoding['compressed'])
    object_bytes = gzip.decompress(compressed)
    check('complete saved object reconstruction', fingerprint(object_bytes) == encoding['object'] == report['object'])
    live = pathlib.Path('/workspace/scratch/root64-forward-next-scalar-repair109/ForwardNextScalarIsolated.olean')
    check('existing physical same object exact', live.is_file() and live.read_bytes() == object_bytes)
    live_paths = [('/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/bin/lean', report['runtime']['compiler']),
                  ('/workspace/scratch/p196-manager365-native-recovery/runtime36/checker/.lake/build/bin/lean4checker', report['runtime']['checker']),
                  ('/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean', report['foundation'])]
    for path, expected in live_paths:
        check('read-only physical dependency ' + pathlib.Path(path).name, fingerprint(pathlib.Path(path).read_bytes()) == expected)
    driver = txt('verify_three_stages.py')
    ast.parse(driver)
    for text in ['resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))',
                 'resource.setrlimit(resource.RLIMIT_CPU,(60,60))',
                 'resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))',
                 'os.sched_setaffinity(0,{cpu})', 'proc.wait(timeout=60)',
                 'os.killpg(proc.pid,signal.SIGKILL)', 'assert not obj.exists() and not report_path.exists()',
                 "log_path.open('xb')", "receipt_path.open('xb')", "assert binding(obj)==report['object']"]:
        check('read-only driver resource/custody guard ' + text, text in driver)

    check('all five actual failed isolated attempts retained', len(scope['failed_attempts']) == 5)
    for i, failure in enumerate(scope['failed_attempts'], 1):
        prefix = 'history/scalar_attempt' + str(i) + '/'
        fr = obj(prefix + 'LEAN_VERIFICATION.json')
        fs = fr['stages'][0]
        check('failed status and sole compile ' + str(i), fr['status'] == 'FAILED' and len(fr['stages']) == 1 and fs['stage'] == 'compile')
        check('actual failed exit and timeout ' + str(i), fs['returncode'] == (1 if i <= 3 else -9) and fs['timed_out'] == (i >= 4))
        check('failed attempt single process ' + str(i), fr['launch_attempts'] == fr['native_processes_started'] == 1)
        check('failed attempt no admitted object ' + str(i), 'object' not in fs and 'object' not in fr and failure['object_admitted'] is False)
        check('failed source/audit exact ' + str(i), fp(prefix + 'ForwardNextScalarIsolated.lean') == fr['source'] == failure['source'] and fp(prefix + 'ForwardNextScalarIsolatedAudit.lean') == fr['audit'] == report['audit'])
        check('failed log exact ' + str(i), fp(prefix + 'compile.log') == fs['log_binding'] == failure['log'])
        check('failed resource receipt exact ' + str(i), fp(prefix + 'compile.resource.json') == fs['resource_receipt'] and fr['limits'] == limits)
        check('failed elapsed evidence exact ' + str(i), failure['seconds'] == fs['seconds'] and failure['returncode'] == fs['returncode'] and failure['timed_out'] == fs['timed_out'])
        failed_decl = txt(prefix + 'REPAIRED_DECLARATION.lean.txt').rstrip()
        failed_full = txt(prefix + 'FULL_SOURCE_REPAIRED.lean.txt')
        check('failed proof same header and whole inverse ' + str(i), failed_decl.split(':= by', 1)[0] == old_decl.split(':= by', 1)[0] and old.replace(old_decl, failed_decl, 1) == failed_full)
        check('failed attempt no provider or pool action ' + str(i), fr['provider_calls'] == fr['accepted_pool_change'] == fr['old_stage_reruns'] == 0)
    guard, no_launch = obj('ATTEMPT3_PRELAUNCH_GUARD.json'), obj('history/attempt3_prelaunch_guards/NO_NATIVE_REPORT.json')
    check('two prelaunch guards start no native process', guard['status'] == 'NO_NATIVE_PROCESS_STARTED' and guard['native_calls'] == 0 and len(guard['guard_failures']) == 2)
    check('frozen zero-stage prelaunch report is not active execution', no_launch['launch_attempts'] == no_launch['native_processes_started'] == 0 and no_launch['stages'] == [])
    check('final exact attempt6 explanation matches ordinary simp', 'no ground omega expansion' in obj('EXACT_SCALAR_ATTEMPT6_REPAIR.json')['change'])
    check('no full consumer or pool admission claimed', report['full_original196_endpoint_compiled'] is False and scope['full_repaired_consumer_compiled'] is False and report['accepted_pool_change'] == scope['accepted_pool_change'] == 0)
    check('no provider or historical stage rerun', report['provider_calls'] == report['old_stage_reruns'] == scope['old_provider_attempts_reopened'] == 0)
    check('P196 remains undecided', report['P196'] == scope['P196'] == 'UNDECIDED')
    return {'schema': 1, 'status': 'PASS' if all(x['pass'] for x in rows) else 'FAIL',
            'checks': len(rows), 'failed': sum(not x['pass'] for x in rows), 'records': rows,
            'review_execution': {'bounded_saved_data_runs': 1, 'lean_processes': 0,
                                 'provider_original_calls': 0, 'old_finite_enumerations': 0,
                                 'historical_author_suite_runs': 0}}


if __name__ == '__main__':
    result = verify(sys.argv[1])
    target = pathlib.Path(sys.argv[2])
    assert not target.exists()
    target.write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
    print(json.dumps({'status': result['status'], 'checks': result['checks'], 'failed': result['failed'],
                      'failures': [x for x in result['records'] if not x['pass']]}))
    raise SystemExit(0 if result['status'] == 'PASS' else 1)
