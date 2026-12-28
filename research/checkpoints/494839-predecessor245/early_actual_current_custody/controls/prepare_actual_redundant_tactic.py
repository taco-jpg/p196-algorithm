from pathlib import Path
import copy, hashlib, json, os, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
OLD = ROOT / 'runtime_pending/actual_continuation/six_eleven_fifth_actual_repair'
ATT = OLD / 'local_447b31_attempt01'
BASE = ROOT / 'runtime_pending/actual_continuation/six_eleven_fifth_actual_source03'
AUTHOR = ROOT / 'runtime_pending/source_repairs/six_eleven_actual_redundant_tactic'
MODULE = 'P196.W20ScalarT240.Terminal0SixElevenFifth'

def pin(b):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}
def enc(v):
    return (json.dumps(v, indent=2) + '\n').encode()
def read(p):
    return json.loads(p.read_bytes())
def write(p, b):
    p.parent.mkdir(parents=True, exist_ok=True)
    with p.open('xb') as f:
        f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == b
    return pin(b)
checks = []
def ck(name, result):
    checks.append({'check': name, 'pass': bool(result)})
    assert result, name

assert not BASE.exists() and not AUTHOR.exists(), 'successor exists; reconcile'
assert not (OLD / 'FAILURE_AUTHENTICATION.json').exists(), 'failure observer exists; reconcile'
source_old = (ATT / 'source_0/SOURCE.lean.txt').read_bytes()
old_pin = pin(source_old)
ck('exact failed source', old_pin['git_blob'] == '447b31707cd859747508e18a1772b9497b583ca2')
before = '    change ((v+1)%10+5)+1+(v+c4.val)/10=\n      (v+1)%10+6+(v+c4.val)/10\n    rw [Nat.add_assoc ((v+1)%10) 5 1]\n'
text_old = source_old.decode()
ck('one exact redundant region', text_old.count(before) == 1)
offset = text_old.index(before)
text_new = text_old.replace(before, '')
source_new = text_new.encode()
new_pin = pin(source_new)
ck('whole reverse exact', text_new[:offset] + before + text_new[offset:] == text_old)
ck('exact diagnostic location', text_old.splitlines()[272].startswith('    change '))
ck('all bytes outside region exact', text_old[:offset] == text_new[:offset] and text_old[offset+len(before):] == text_new[offset:])
result_raw = (ATT / 'source_0/RESULT.json').read_bytes()
result = json.loads(result_raw)
global_raw = (ATT / 'RESULT.json').read_bytes()
global_result = json.loads(global_raw)
cfg_old = read(OLD / 'CONFIG.json')
imports_raw = (OLD / 'IMPORTS.json').read_bytes()
imports = json.loads(imports_raw)
out = (ATT / 'source_0/STDOUT.txt').read_bytes()
err = (ATT / 'source_0/STDERR.txt').read_bytes()
ck('exact source outcome', pin(result_raw)['git_blob'] == 'aa044ca9e1576b49bd2bc0dffd5e32a9a7306eb1' and result['source'] == old_pin)
ck('one failed original', result['status'] == 'FAILURE' and result['returncode'] == 1 and result['compiler_invocations'] == 1 and not result['adoptable_object'] and result['object'] is None)
ck('exact global outcome', global_result['results'] == [dict(result, result_pin=pin(result_raw))] and global_result['failure_count'] == 1 and global_result['pass_count'] == global_result['blocked_count'] == 0)
ck('bounded original', result['limits'] == cfg_old['limits'] == {'wall_seconds_per_source': 1200, 'address_space_bytes': 6442450944, 'threads': 1})
ck('original controls bound', global_result['config'] == pin((OLD / 'CONFIG.json').read_bytes()) and global_result['hydration'] == pin(imports_raw))
ck('consumed before original', result['consumed'] == pin((ATT / 'source_0/CONSUMED.json').read_bytes()) and global_result['batch_consumed'] == pin((ATT / 'BATCH_CONSUMED.json').read_bytes()))
ck('whole diagnostics exact', pin(out) == result['stdout'] and pin(err) == result['stderr'] and not err)
ck('one observed diagnostic', out.decode().count('error:') == 1 and ':273:4: error: no goals to be solved' in out.decode())
audits = result['printed_axioms']
ck('six observed audits', len(audits) == 6 and [x['declaration'] for x in audits] == cfg_old['sources'][0]['prints'])
ck('two clean and four rejected', all(set(x['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'} for x in audits[:2]) and all('sorryAx' in x['axioms'] for x in audits[2:]))
ck('compiler original identity', pin(Path(result['command'][0]).read_bytes()) == global_result['executable'] == read(ROOT / 'runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json')['executable'])
ck('thirty-one originals', len(imports['installed']) == len({x['module'] for x in imports['installed']}) == 31)
for row in imports['installed']:
    path = Path(row['path']); isolated = ATT / 'objects' / Path(*row['module'].split('.')).with_suffix('.olean')
    ck('unchanged original ' + row['module'], pin(path.read_bytes()) == row['object'] == pin(isolated.read_bytes()) and path.stat().st_mode & 0o222 == isolated.stat().st_mode & 0o222 == 0)
api_old_raw = (OLD / 'SOURCE_API.json').read_bytes()
api_old = json.loads(api_old_raw)
ck('closed prior full API', pin(api_old_raw)['git_blob'] == '52a7603960fc976b461eee30b6ee3bf5279baeb4' and api_old['counts'] == {'own': 8, 'called': 31, 'whole_sources': 11, 'prints': 6})
api = copy.deepcopy(api_old)
changed = []
for row in api['own']:
    old_full = row['full']
    ck('old complete body ' + row['name'], old_full in text_old and pin(old_full.encode()) == row['full_pin'])
    row['full'] = old_full.replace(before, '')
    row['body'] = row['body'].replace(before, '')
    if row['full'] != old_full:
        changed.append(row['name'])
    row['source'] = new_pin
    row['full_pin'] = pin(row['full'].encode())
    row['body_pin'] = pin(row['body'].encode())
    start = text_new.index(row['full']); end = start + len(row['full'])
    row['span'] = {'char_start': start, 'char_end': end, 'byte_start': len(text_new[:start].encode()), 'byte_end': len(text_new[:end].encode())}
    ck('complete current body/type ' + row['name'], text_new.count(row['full']) == 1 and row['type'] + row['separator'] + row['body'] == row['full'] and pin(row['type'].encode()) == row['type_pin'])
ck('only named proof changes', changed == ['caps_base_173611_fifth_cover'])
ck('all called interfaces retained', api['called'] == api_old['called'] and all(x['source'] != old_pin for x in api['called']))
for row in api['whole_sources']:
    if row['pin'] == old_pin:
        ck('whole prior source binding', row['source_text'] == text_old)
        row['source_text'] = text_new; row['pin'] = new_pin
        row['local_source'] = str(AUTHOR / 'Terminal0SixElevenFifth.lean')
        row['native_status'] = 'NOT_INVOKED'
ck('all complete source identities', all(pin(x['source_text'].encode()) == x['pin'] for x in api['whole_sources']))
for pattern, label in [(r'^import .+$', 'imports'), (r'^set_option .+$', 'options'), (r'^#print axioms .+$', 'audit commands')]:
    ck('unchanged ' + label, re.findall(pattern, text_new, re.M) == re.findall(pattern, text_old, re.M))
ck('exact public types retained', [x['type'] for x in api['own']] == [x['type'] for x in api_old['own']])
ck('seven other declarations retained', sum(x['full'] == y['full'] for x, y in zip(api['own'], api_old['own'])) == 7)
assert not (ROOT / 'runtime_cache/accepted_imports' / Path(*MODULE.split('.')).with_suffix('.olean')).exists()
assert shutil.disk_usage(ROOT).free >= 268435456 + sum(x['object']['bytes'] for x in imports['installed'])
inverse = {'schema': 'p196-single-region-whole-source-inverse-v1', 'before': old_pin, 'after': new_pin,
           'char_offset': offset, 'removed': before, 'inserted': '', 'whole_forward_exact': True, 'whole_reverse_exact': True,
           'declarations_changed': changed, 'types_changed': 0, 'audits_changed': 0}
failure_auth = {'schema': 'p196-actual447b-original-failure-authentication-v1', 'status': 'ONE_FAILED_ORIGINAL_NO_OBJECT_ACCEPTED',
                'source_result': pin(result_raw), 'global_result': pin(global_raw), 'source': old_pin, 'stdout': pin(out), 'stderr': pin(err),
                'process': {k: result[k] for k in ['returncode', 'elapsed_seconds', 'termination', 'limits', 'compiler_invocations']},
                'printed_axioms': audits, 'accepted_objects': 0, 'accepted_replays': 0,
                'original_endpoint_requests': 0, 'checks': checks, 'pass_checks': len(checks), 'fail_checks': 0}
comparison = {'schema': 'p196-narrow-tactic-repair-comparison-v1', 'count': len(checks), 'passed': len(checks), 'failed': [], 'checks': checks, 'native_invocations': 0}
api['status'] = 'NARROW_THREE_LINE_DELETION_API_COMPLETE_NATIVE_PENDING'
api['qualification'] = 'One observed redundant tactic region removed. All eight types, seven other declarations, imports, options, and six inline audits are unchanged; no native claim.'
cfg = copy.deepcopy(cfg_old)
cfg['schema'] = 'p196-local-six-eleven-fifth-actual-source03-v1'
cfg['sources'][0].update({'source_file': str(AUTHOR / 'Terminal0SixElevenFifth.lean'), 'pin': new_pin,
                        'prior_status': 'CHANGED_SOURCE_AFTER_OBSERVED_REDUNDANT_TACTIC'})
history = {'first_timeout': read(OLD / 'ORIGINAL_HISTORY.json'), 'second_failure': {'source': old_pin, 'result': pin(result_raw),
           'global_result': pin(global_raw), 'stdout': pin(out), 'status': 'FAILURE_NO_GOALS_TO_BE_SOLVED'},
           'total_prior_actual_invocations': 2, 'accepted_actual_objects': 0, 'accepted_replays': 0}
author_report = {'schema': 'p196-actual-source03-narrow-author-report-v1', 'status': 'COMPLETE_SOURCE_INTERFACE_NATIVE_PENDING',
                 'source': new_pin, 'prior_source': old_pin, 'api': pin(enc(api)), 'inverse': pin(enc(inverse)),
                 'comparison': pin(enc(comparison)), 'scope': cfg['scope'], 'changes': {'removed_tactic_lines': 3,
                 'proof_bodies_changed': 1, 'types_changed': 0, 'unchanged_complete_declarations': 7},
                 'original_history': history, 'native_invocations': 0}
cfg['authorization'] = {'text': 'Root authorized statement-preserving repairs after complete author source/interface checks. This exact observed three-line deletion is now checked; only this changed Actual is invoked.',
                        'source_report': pin(enc(author_report)), 'source_api': pin(enc(api)), 'source_inverse': pin(enc(inverse)),
                        'source_comparison': pin(enc(comparison)), 'prior_authorization': cfg_old['authorization'],
                        'original_history': history, 'scope': cfg['scope']}
projection = read(OLD / 'PROJECTION.json')
projection['schema'] = 'p196-actual-source03-current-projection-v1'
projection['original_history'] = history
projection['current_source'] = new_pin
projection['current_author_report'] = pin(enc(author_report))
old_runner_path = OLD / 'run_local_447b31_once.py'
old_runner = old_runner_path.read_text(); runner = old_runner
tag = new_pin['git_blob'][:6]
edits = [('runtime_pending/actual_continuation/six_eleven_fifth_actual_repair', 'runtime_pending/actual_continuation/six_eleven_fifth_actual_source03'),
         ('local_447b31_attempt01', 'local_' + tag + '_attempt01'),
         ('p196-local-six-eleven-fifth-actual-repair', 'p196-local-six-eleven-fifth-actual-source03')]
ops = []
for before_text, after_text in edits:
    count = runner.count(before_text); assert count > 0
    runner = runner.replace(before_text, after_text)
    ops.append({'before': before_text, 'after': after_text, 'occurrences': count})
back = runner
for op in reversed(ops):
    assert back.count(op['after']) == op['occurrences']; back = back.replace(op['after'], op['before'])
assert back == old_runner
runner_inverse = {'baseline': pin(old_runner.encode()), 'baseline_path': str(old_runner_path), 'current': pin(runner.encode()), 'operations': ops, 'whole_reverse_exact': True}
failure_pin = write(OLD / 'FAILURE_AUTHENTICATION.json', enc(failure_auth))
pins = {}
for name, raw in [('Terminal0SixElevenFifth.lean', source_new), ('BASELINE.lean.txt', source_old),
                  ('COMPLETE_API.json', enc(api)), ('WHOLE_INVERSE.json', enc(inverse)),
                  ('COMPARISON.json', enc(comparison)), ('REPORT.json', enc(author_report))]:
    pins['author/' + name] = write(AUTHOR / name, raw)
for name, raw in [('CONFIG.json', enc(cfg)), ('IMPORTS.json', imports_raw), ('PROJECTION.json', enc(projection)),
                  ('ORIGINAL_HISTORY.json', enc(history)), ('SOURCE_REPORT.json', enc(author_report)),
                  ('SOURCE_API.json', enc(api)), ('SOURCE_INVERSE.json', enc(inverse)), ('SOURCE_COMPARISON.json', enc(comparison)),
                  ('AGENTS_CURRENT.md', (OLD / 'AGENTS_CURRENT.md').read_bytes()),
                  ('PRECEDING_FAILURE_AUTHENTICATION.json', enc(failure_auth)),
                  ('RUNNER_INVERSE.json', enc(runner_inverse)), ('run_local_' + tag + '_once.py', runner.encode())]:
    pins[name] = write(BASE / name, raw)
print(json.dumps({'status': 'PREPARED_NOT_INVOKED', 'source': new_pin, 'source_path': str(AUTHOR / 'Terminal0SixElevenFifth.lean'),
                  'scope': cfg['scope'], 'source_checks': len(checks), 'failure_authentication': failure_pin,
                  'runner_path': str(BASE / ('run_local_' + tag + '_once.py')), 'pins': pins}))
