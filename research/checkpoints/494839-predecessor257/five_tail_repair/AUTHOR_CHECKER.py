from pathlib import Path
import copy
import hashlib
import json
import re
import shutil

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/return_five_six_trap'
B = D / 'five_tail_type_successor/packet'
P = D / 'five_tail_selection_repair/packet'
P.mkdir(parents=True, exist_ok=True)
ALG = 'P196.W20ScalarT240.Terminal0FiveTailAlgebra'
ACT = 'P196.W20ScalarT240.Terminal0FiveTailActual'
CURRENT = D / 'five_tail_selection_repair/source/P196/W20ScalarT240/Terminal0FiveTailAlgebra.lean'
ORIGINAL = R / 'runtime_pending/actual_continuation/five_tail/local_five_tail_attempt01/source_0'


def pin(value):
    data = value if isinstance(value, bytes) else value.encode()
    return dict(git_blob=hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
                bytes=len(data), sha256=hashlib.sha256(data).hexdigest())


def save(name, value):
    target = P / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n')
    return pin(target.read_bytes())


def write_text(name, value):
    target = P / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(value)


def parse(text, module, path):
    namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
    starts = list(re.finditer(r'^(?:(private) )?(theorem|def|abbrev|structure) ([A-Za-z0-9_]+)', text, re.M))
    records = []
    for i, match in enumerate(starts):
        end = starts[i + 1].start() if i + 1 < len(starts) else len(text)
        full = text[match.start():end]
        for stop in ['\n#print axioms', '\nend ' + namespace]:
            k = full.find(stop)
            if k >= 0:
                full = full[:k]
        full = full.rstrip()
        end = match.start() + len(full)
        separator = re.search(r' where\n' if match.group(2) == 'structure' else r'\s+:=', full)
        assert separator, (module, match.group(3))
        row = dict(name=match.group(3), qualified_name=namespace + '.' + match.group(3),
                   kind=match.group(2), visibility='private' if match.group(1) else 'public',
                   module=module, source_file=path, source=pin(text),
                   span=dict(char_start=match.start(), char_end=end,
                             byte_start=len(text[:match.start()].encode()), byte_end=len(text[:end].encode())),
                   full=full, type=full[:separator.start()], separator=separator.group(), body=full[separator.end():])
        for key in ['full', 'type', 'body']:
            row[key + '_pin'] = pin(row[key])
        records.append(row)
    prints = [dict(module=module, name=namespace + '.' + m.group(1), command=m.group())
              for m in re.finditer(r'^#print axioms (\S+)$', text, re.M)]
    return records, prints


baseline = json.loads((B / 'COMPLETE_API.json').read_text())
old_sources = {s['module']: s for s in baseline['whole_sources']}
before = old_sources[ALG]['source_text']
after = CURRENT.read_text()
assert pin(before)['git_blob'] == '6bd85bd2357db8baa1d9e1a59a581b60ffff7156'
assert pin(after)['git_blob'] == '77917da0092cf9fb406bd0759c6a55fc5706afe1'
assert (ORIGINAL / 'SOURCE.lean.txt').read_text() == before

whole = copy.deepcopy(baseline['whole_sources'])
for source in whole:
    if source['module'] == ALG:
        source.update(source_text=after, pin=pin(after), local_source=str(CURRENT),
                      native_status='CHANGED_SOURCE_NOT_INVOKED_AFTER_REJECTED_HEARTBEAT_ORIGINAL')
    elif source['module'] == ACT:
        source['native_status'] = 'BLOCKED_NOT_INVOKED_PENDING_REPAIRED_ALGEBRA'
    write_text(source['path'], source['source_text'])
source_map = {s['module']: s for s in whole}
own = []
prints = []
for module in [ALG, ACT]:
    source = source_map[module]
    records, audits = parse(source['source_text'], module, source['path'])
    own.extend(records)
    prints.extend(audits)
called = copy.deepcopy(baseline['called'])
checks = []


def check(name, value):
    checks.append(dict(name=name, pass_=bool(value)))


for source in whole:
    check(source['module'] + ' complete source identity', pin(source['source_text']) == source['pin'])
    check(source['module'] + ' physical complete bytes', pin((P / source['path']).read_bytes()) == source['pin'])
for row in own + called:
    source = source_map[row['module']]
    text = source['source_text']
    span = row['span']
    check(row['qualified_name'] + ' source pin', row['source'] == source['pin'])
    check(row['qualified_name'] + ' complete character span', text[span['char_start']:span['char_end']] == row['full'])
    check(row['qualified_name'] + ' complete byte span', text.encode()[span['byte_start']:span['byte_end']].decode() == row['full'])
    check(row['qualified_name'] + ' type separator body', row['type'] + row['separator'] + row['body'] == row['full'])
    for key in ['full', 'type', 'body']:
        check(row['qualified_name'] + ' ' + key + ' identity', pin(row[key]) == row[key + '_pin'])

old_records = {(r['module'], r['name']): r for r in baseline['own']}
new_records = {(r['module'], r['name']): r for r in own}
for key, row in old_records.items():
    check(row['qualified_name'] + ' original public/private type exact', new_records[key]['type'] == row['type'])
    if key != (ALG, 'five_tail_selection'):
        check(row['qualified_name'] + ' complete old declaration unchanged', new_records[key]['full'] == row['full'])
added = [r for r in own if (r['module'], r['name']) not in old_records]
check('eleven private helper additions only', len(added) == 11 and all(r['visibility'] == 'private' and r['module'] == ALG for r in added))
check('complete original declaration set retained', set(old_records) <= set(new_records))
check('public declaration names unchanged',
      {(r['module'], r['name']) for r in own if r['visibility'] == 'public'} ==
      {(r['module'], r['name']) for r in baseline['own'] if r['visibility'] == 'public'})
check('all twelve audits exact and ordered', prints == baseline['prints'])
check('Algebra imports and options exact',
      re.findall(r'^(?:import|set_option) .+$', before, re.M) == re.findall(r'^(?:import|set_option) .+$', after, re.M))
check('Actual complete source unchanged', source_map[ACT]['source_text'] == old_sources[ACT]['source_text'])
check('Actual current pin exact', source_map[ACT]['pin']['git_blob'] == 'ae799d5d5535f20ccf1a5a86fa6f7ef05ff18ac9')
check('no proof holes or added axioms', re.search(r'\b(?:sorry|admit|axiom)\b', after) is None)
check('no native decider or evaluator commands', re.search(r'\bnative_decide\b|^#(?:eval|reduce)', after, re.M) is None)
check('four closed finite certificates', sum('Fin 2' in r['type'] and r['body'].strip() == 'by decide' for r in added) == 4)
check('named chain removed before cases',
      after.index('  subst n\n', after.index('theorem five_tail_selection')) < after.index('  rcases hy', after.index('theorem five_tail_selection')))
check('only isolated arithmetic helpers use omega in repair', 'omega' not in new_records[(ALG, 'five_tail_selection')]['body'])
check('trap premise retained exactly', '(trap : y=9 → a=1 → b=0)' in new_records[(ALG, 'five_tail_selection')]['type'])

insertion_start = before.index('theorem five_tail_selection ')
insertion_end = after.index('theorem five_tail_selection ')
old_start = before.index(' := by\n', insertion_start) + len(' := by\n')
old_end = before.index('\n#print axioms', old_start)
new_start = after.index(' := by\n', insertion_end) + len(' := by\n')
new_end = after.index('\n#print axioms', new_start)
regions = [dict(before_start=insertion_start, before_end=insertion_start,
                after_start=insertion_start, after_end=insertion_end,
                before='', after=after[insertion_start:insertion_end]),
           dict(before_start=old_start, before_end=old_end, after_start=new_start, after_end=new_end,
                before=before[old_start:old_end], after=after[new_start:new_end])]
forward = before
for region in reversed(regions):
    forward = forward[:region['before_start']] + region['after'] + forward[region['before_end']:]
inverse = after
for region in reversed(regions):
    inverse = inverse[:region['after_start']] + region['before'] + inverse[region['after_end']:]
check('two-region complete forward equality', forward == after)
check('two-region complete inverse equality', inverse == before)
save('WHOLE_INVERSE.json', dict(schema='p196-five-tail-selection-two-region-inverse-v1',
     before=pin(before), after=pin(after), before_text=before, after_text=after, regions=regions,
     forward_exact=forward == after, inverse_exact=inverse == before))

api = dict(schema='p196-five-tail-selection-repair-api-v1', status='SOURCE_INTERFACE_ONLY_NATIVE_PENDING',
           own=own, called=called, whole_sources=whole, prints=prints,
           counts=dict(own=len(own), called=len(called), whole_sources=len(whole), prints=len(prints)),
           qualification=dict(public_types_unchanged=True, old_failure_rejected=True,
                              actual_source_unchanged=True, author_native_calls=0, query_replays=0))
save('COMPLETE_API.json', api)
projection = json.loads((B / 'NATIVE_PROJECTION.json').read_text())
projection.update(schema='p196-five-tail-selection-repair-native-v1', status='READY_FOR_RUNTIME_CHANGED_SOURCE_THEN_FIRST_ACTUAL')
projection['subjects'][0].update(source=pin(after), path=str(CURRENT),
                                prior_status='REJECTED_ORIGINAL_6BD_HEARTBEAT_FAILURE', native_status='NOT_INVOKED')
projection['subjects'][1].update(prior_status='BLOCKED_NOT_INVOKED', native_status='NOT_INVOKED')
projection['original_failure'] = pin((ORIGINAL / 'RESULT.json').read_bytes())
projection['invocation_order'] = [dict(module=ALG, condition='Changed source only; preserve rejected original.'),
                                  dict(module=ACT, condition='First invocation only after current Algebra PASS and raw acceptance.')]
native_old = json.loads((R / 'runtime_pending/actual_continuation/five_tail/PROJECTION.json').read_text())
check('same complete accepted import map', projection['complete_import_map'] == native_old['complete_import_map'])
baseline_rows = {r['module']: r for r in projection['accepted_rows']}
runtime_rows = {r['module']: r for r in native_old['accepted_rows']}
check('same eighty-four original module names', set(baseline_rows) == set(runtime_rows))
for module, old_row in baseline_rows.items():
    current_row = runtime_rows[module]
    check(module + ' original metadata unchanged apart from verified local paths',
          {k: v for k, v in old_row.items() if k not in ['path', 'runtime_path_binding']} ==
          {k: v for k, v in current_row.items() if k not in ['path', 'runtime_path_binding']})
projection['accepted_rows'] = copy.deepcopy(native_old['accepted_rows'])
projection['accepted_row_binding'] = dict(source=pin((R / 'runtime_pending/actual_continuation/five_tail/PROJECTION.json').read_bytes()),
                                         qualification='Exact current Runtime rows; only previously verified canonical local path bindings differ from the older author snapshot.')
check('same two-subject scope and limits', projection['scope'] == dict(subjects=2, accepted_originals=84, modules=86, audits=12)
      and projection['limits'] == dict(wall_seconds=1200, address_space_bytes=6442450944, max_heartbeats=8000000))
save('NATIVE_PROJECTION.json', projection)
algebra_projection = json.loads((B / 'ALGEBRA_NATIVE_PROJECTION.json').read_text())
algebra_projection.update(schema='p196-five-tail-selection-repair-algebra-native-v1', status='READY_FOR_RUNTIME_CHANGED_SOURCE_INVOCATION')
algebra_projection['subject'] = copy.deepcopy(projection['subjects'][0])
algebra_projection['original_failure'] = projection['original_failure']
algebra_projection['accepted_rows'] = [copy.deepcopy(runtime_rows[r['module']]) for r in algebra_projection['accepted_rows']]
save('ALGEBRA_NATIVE_PROJECTION.json', algebra_projection)
save('SOURCE_INDEX.json', dict(schema='p196-five-tail-selection-repair-source-index-v1',
     sources=[dict(module=m, source=source_map[m]['pin'], path=source_map[m]['path'], local_source=source_map[m]['local_source'],
                   imports=[dict(module=x, source=source_map[x]['pin'] if x != 'Std' else None)
                            for x in projection['complete_import_map'][m]]) for m in [ALG, ACT]]))

for name in ['SOURCE.lean.txt', 'STDOUT.txt', 'STDERR.txt', 'RESULT.json']:
    target = P / 'history/failed_original' / name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ORIGINAL / name, target)
for name in ['HANDOFF.json', 'INDEX.json', 'COMPLETE_API.json', 'NATIVE_PROJECTION.json']:
    target = P / 'history/source02' / name
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(B / name, target)
failure = json.loads((ORIGINAL / 'RESULT.json').read_text())
check('original failure has no adopted object', failure['status'] == 'FAILURE' and failure['object'] is None and not failure['adoptable_object'])
check('retained failure and stdout exact', pin((ORIGINAL / 'RESULT.json').read_bytes())['git_blob'] == '2091d0131a79987eb34fa8929739540c09104f09'
      and pin((ORIGINAL / 'STDOUT.txt').read_bytes())['git_blob'] == 'e2703e4cf4bf49265a4a6239e0f162086ff273f6')
save('FINDING.json', dict(status='OBSERVED_HEARTBEAT_FAILURE_PROOF_FACTORIZATION',
     original_source=pin(before), original_result=pin((ORIGINAL / 'RESULT.json').read_bytes()),
     original_stdout=pin((ORIGINAL / 'STDOUT.txt').read_bytes()),
     elapsed_seconds=failure['elapsed_seconds'], source_locations=['87:28', '89:2'],
     measured_failure='Maximum eight million heartbeats reached in five_tail_selection. Entire original module rejected; no object.',
     current_source=pin(after), actual_source=source_map[ACT]['pin'],
     change='Substitute the named chain, then isolate four sixteen-case Fin-2 certificates at j=11,12,14,15. All public declarations and the Actual source stay exact.',
     unchanged_limits=projection['limits'], native_owner='runtime_setup', author_native_calls=0))
save('ARGUMENT.json', dict(status='SOURCE_ONLY_NATIVE_PENDING',
     entry='Identical original five_tail_selection assumptions and conclusion, including the retained trap premise.',
     chain='n,m,w,r are substituted before the y split. Three private arithmetic definitions expose only the necessary finite expressions.',
     fixed_j='y=9 gives j=14 or15; y=15 gives11; y=16 gives12; y=18 gives14. The four private certificates quantify only b,c,d,e in Fin 2.',
     cases='j=11 or15 contradicts the output lower bound. j=14 forces output9 and b=c=1,d=e=0. j=12 forces output9 with the original two correlated cut alternatives.',
     scope='Kernel finite certificates are author source only until Runtime compiles this changed source; no external finite evaluator or physical query was run.',
     actual='The unchanged same-row Actual caller ae799 remains blocked until current Algebra acceptance. No premise or source expansion is introduced.'))
report = dict(schema='p196-five-tail-selection-repair-comparison-v1', status='PASS' if all(c['pass_'] for c in checks) else 'FAIL',
              passed=sum(c['pass_'] for c in checks), failed=sum(not c['pass_'] for c in checks), checks=checks)
save('COMPARISON.json', report)
assert not report['failed'], [c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__), P / 'AUTHOR_CHECKER.py')
files = {str(f.relative_to(P)): pin(f.read_bytes()) for f in sorted(P.rglob('*'))
         if f.is_file() and str(f.relative_to(P)) not in ['INDEX.json', 'HANDOFF.json']}
index = save('INDEX.json', dict(schema='p196-five-tail-selection-repair-index-v1', files=files))
handoff = save('HANDOFF.json', dict(schema='p196-five-tail-selection-repair-handoff-v1',
    status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING', index=index, api=pin((P / 'COMPLETE_API.json').read_bytes()),
    inverse=pin((P / 'WHOLE_INVERSE.json').read_bytes()), comparison=pin((P / 'COMPARISON.json').read_bytes()),
    native_projection=pin((P / 'NATIVE_PROJECTION.json').read_bytes()),
    algebra_native_projection=pin((P / 'ALGEBRA_NATIVE_PROJECTION.json').read_bytes()),
    sources=projection['subjects'], counts=api['counts'], checks=report['passed'], scope=projection['scope'],
    native_owner='runtime_setup', author_native_calls=0))
print(json.dumps(dict(handoff=handoff, index=index, api=pin((P / 'COMPLETE_API.json').read_bytes()),
                     inverse=pin((P / 'WHOLE_INVERSE.json').read_bytes()), sources=projection['subjects'],
                     counts=api['counts'], scope=projection['scope'], checks=report['passed']), indent=2))
