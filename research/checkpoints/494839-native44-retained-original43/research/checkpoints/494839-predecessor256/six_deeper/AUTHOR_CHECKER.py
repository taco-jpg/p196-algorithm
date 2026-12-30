from pathlib import Path
import re, json, hashlib, shutil, difflib

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/return_five_six_trap'
P = D / 'six_tail_packet'
P.mkdir(parents=True, exist_ok=True)

def pin(value):
    b = value if isinstance(value, bytes) else value.encode()
    return dict(git_blob=hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
                bytes=len(b), sha256=hashlib.sha256(b).hexdigest())

def save(name, value):
    p = P / name
    p.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(value, ensure_ascii=False, indent=2) + '\n'
    p.write_text(text)
    return pin(text)

def parse(src, module, path, status):
    text = src.read_text()
    ns = re.search(r'^namespace (\S+)', text, re.M).group(1)
    starts = list(re.finditer(r'^(?:(private) )?(theorem|def|abbrev|structure) ([A-Za-z0-9_]+)', text, re.M))
    records = []
    for i, m in enumerate(starts):
        end = starts[i + 1].start() if i + 1 < len(starts) else len(text)
        block = text[m.start():end]
        for stop in ['\n#print axioms', '\nend ' + ns]:
            j = block.find(stop)
            if j >= 0:
                block = block[:j]
        block = block.rstrip()
        end = m.start() + len(block)
        pattern = r' where\n' if m.group(2) == 'structure' else r'\n  \|' if m.group(3) == 'norm' and module.endswith('.Spec') else r'\s+:='
        sep = re.search(pattern, block)
        assert sep, (module, m.group(3))
        record = dict(name=m.group(3), qualified_name=ns + '.' + m.group(3), kind=m.group(2),
                      visibility='private' if m.group(1) else 'public', module=module,
                      source_file=path, source=pin(text),
                      span=dict(char_start=m.start(), char_end=end,
                                byte_start=len(text[:m.start()].encode()), byte_end=len(text[:end].encode())),
                      full=block, type=block[:sep.start()], separator=sep.group(), body=block[sep.end():])
        for k in ['full', 'type', 'body']:
            record[k + '_pin'] = pin(record[k])
        records.append(record)
    prints = [dict(module=module, name=ns + '.' + m.group(1), command=m.group(0))
              for m in re.finditer(r'^#print axioms (\S+)$', text, re.M)]
    source = dict(module=module, namespace=ns, path=path, source_text=text, pin=pin(text),
                  local_source=str(src), native_status=status)
    target = P / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text)
    return source, records, prints

refs = {}
for ap in [D / 'six_phase5_packet/COMPLETE_API.json',
           D / 'return_six_fourteen_repair/packet/COMPLETE_API.json',
           D / 'low_nine_repair/packet/COMPLETE_API.json']:
    for s in json.loads(ap.read_text())['whole_sources']:
        refs[s['module']] = ap.parent / s['path']
refs['P196.W20ScalarT240.Terminal0SixPhase5Algebra'] = D / 'source/P196/W20ScalarT240/Terminal0SixPhase5Algebra.lean'
refs['P196.W20ScalarT240.Terminal0SixPhase5Actual'] = D / 'source/P196/W20ScalarT240/Terminal0SixPhase5Actual.lean'
refs['P196.W20ScalarT240.Terminal0LowNineActual'] = D / 'low_nine_repair/source/P196/W20ScalarT240/Terminal0LowNineActual.lean'
refs['P196.W20ScalarT240.Terminal76ReturnSixTrapActual'] = D / 'return_six_fourteen_repair/source/P196/W20ScalarT240/Terminal76ReturnSixTrapActual.lean'

names = ['Spec', 'Tail', 'ColumnNormalization', 'ExceptionalPrefix', 'OuterHead', 'HeadDomains',
         'ActualPrefixForward', 'PrefixNextBaseTransport', 'Terminal76BoundaryAlgebra',
         'Terminal0SixPhase5Algebra', 'Terminal0SixPhase5Actual', 'Terminal0LowNineAlgebra',
         'Terminal0LowNineActual', 'Terminal76ReturnSixTrapActual', 'Terminal76FifthThreeSeventhActual']
pending = {'P196.W20ScalarT240.Terminal0SixPhase5Algebra', 'P196.W20ScalarT240.Terminal0SixPhase5Actual'}
whole, called, own, prints, subjects = [], [], [], [], []
for name in names:
    module = 'P196.W20ScalarT240.' + name
    status = 'SOURCE_INTERFACE_CLOSED_RUNTIME_ORIGINAL_PENDING' if module in pending else 'ACCEPTED_ORIGINAL_RESTORE_ONLY'
    s, ds, _ = parse(refs[module], module, 'reference/' + module.replace('.', '/') + '.lean.txt', status)
    whole.append(s)
    called.extend(ds)
for name in ['Terminal0SixBadTailAlgebra', 'Terminal0SixBadTailActual', 'Terminal0SixNineSelected']:
    module = 'P196.W20ScalarT240.' + name
    s, ds, ps = parse(D / 'source/P196/W20ScalarT240' / (name + '.lean'), module,
                      'source/' + module.replace('.', '/') + '.lean.txt', 'NOT_INVOKED')
    whole.append(s)
    subjects.append(s)
    own.extend(ds)
    prints.extend(ps)
sm = {s['module']: s for s in whole}
checks = []
def ck(name, value):
    checks.append(dict(name=name, pass_=bool(value)))

for s in whole:
    ck(s['module'] + ' source identity', pin(s['source_text']) == s['pin'])
    ck(s['module'] + ' physical source identity', pin((P / s['path']).read_bytes()) == s['pin'])
for rec in own + called:
    t, sp = sm[rec['module']]['source_text'], rec['span']
    ck(rec['qualified_name'] + ' character span', t[sp['char_start']:sp['char_end']] == rec['full'])
    ck(rec['qualified_name'] + ' UTF8 span', t.encode()[sp['byte_start']:sp['byte_end']].decode() == rec['full'])
    ck(rec['qualified_name'] + ' complete declaration split', rec['type'] + rec['separator'] + rec['body'] == rec['full'])
    for k in ['full', 'type', 'body']:
        ck(rec['qualified_name'] + ' ' + k + ' identity', pin(rec[k]) == rec[k + '_pin'])
for s in subjects:
    ck(s['module'] + ' no holes', re.search(r'\b(sorry|admit|axiom)\b', s['source_text']) is None)
    ck(s['module'] + ' complete direct source bindings', all(m == 'Std' or m in sm for m in re.findall(r'^import (\S+)$', s['source_text'], re.M)))

graph, rows = {}, {}
seed = D / 'six_phase5_packet/NATIVE_PROJECTION.json'
v = json.loads(seed.read_text())
graph.update(v['complete_import_map'])
rows.update({r['module']: r for r in v['accepted_rows']})
history = [('six_phase5', D / 'six_phase5_packet', ['HANDOFF.json', 'INDEX.json', 'NATIVE_PROJECTION.json'])]
for name in ['return_six_fourteen_repair', 'low_nine_profiles_repair']:
    rt = R / 'runtime_pending/actual_continuation' / name
    v = json.loads((rt / 'PROJECTION.json').read_text())
    graph.update(v['complete_import_map'])
    rows.update({r['module']: r for r in v['accepted_rows']})
    rows.update({r['module']: r for r in json.loads((rt / 'ACCEPTED_ORIGINALS.json').read_text())})
    history.append((name, rt, ['PROJECTION.json', 'ACCEPTED_ORIGINALS.json', 'AUTHENTICATION.json']))
for tag, folder, files in history:
    for name in files:
        target = P / 'history' / tag / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(folder / name, target)
new = {s['module'] for s in subjects}
for s in subjects:
    graph[s['module']] = re.findall(r'^import (\S+)$', s['source_text'], re.M)
order = []
def visit(module):
    if module == 'Std' or module in order:
        return
    assert module in graph, ('missing import graph', module)
    if module not in new | pending:
        assert module in rows, ('missing exact accepted original', module)
    for dep in graph[module]:
        visit(dep)
    order.append(module)
for s in subjects:
    visit(s['module'])
accepted = [rows[m] for m in order if m not in new | pending]
for module in names:
    module = 'P196.W20ScalarT240.' + module
    if module in pending:
        continue
    row = rows[module]
    source = row.get('source')
    ck(module + ' exact accepted source', source == sm[module]['pin'] if source else row['source_sha256'] == sm[module]['pin']['sha256'])
for module in ['P196.W20ScalarT240.Terminal0LowNineActual', 'P196.W20ScalarT240.Terminal76ReturnSixTrapActual']:
    row = rows[module]
    ck(module + ' accepted raw full identity', pin(Path(row['path']).read_bytes()) == row['object'])
ck('exact current LowNine828f', sm['P196.W20ScalarT240.Terminal0LowNineActual']['pin']['git_blob'] == '828f43176b6a01abc4c2eb0a0686f624a69127d1')
ck('exact accepted ReturnSix8712', sm['P196.W20ScalarT240.Terminal76ReturnSixTrapActual']['pin']['git_blob'] == '8712b339d2c04bea06993d7889aa16d31abde3b3')
ck('no held manager source', not any(m in order for m in ['P196.W20ScalarT240.Terminal73TwoCell', 'P196.W20ScalarT240.Terminal73ThreeCellFinite', 'P196.W20ScalarT240.Terminal73ThreeCellActual']))
ck('seventeen audit commands', len(prints) == 17)
ck('new proof normalizes actual phase3 omitted carry', 'change d.val=highCarryAt' in subjects[1]['source_text'])
ck('late bound uses same nextBase row', 'have bound : (rows.getD (nextBase base) []).getD 5 0≤13' in subjects[1]['source_text'])
ck('late consumers retain allowed next base', all('nextBase_allowed base hb' in s['source_text'] for s in subjects[1:]))
ck('explicit old carry premise now proved', 'caps_base_17361069_phase3_cut4_one' in subjects[2]['source_text'] and 'caps_base_17361069_high_carry_profile width rows hc base hb hw hentry h3' in subjects[2]['source_text'])

old_path = D / 'history/six_nine_selected/Terminal0SixNineSelected.uninvoked01.lean.txt'
if old_path.exists():
    before, after = old_path.read_text(), subjects[2]['source_text']
    old_s, old_decls, old_prints = parse(old_path, subjects[2]['module'], 'history/six_nine_selected/Terminal0SixNineSelected.uninvoked01.lean.txt', 'UNINVOKED_HISTORICAL_DRAFT')
    current_public = {r['name']: r['type'] for r in own if r['module'] == subjects[2]['module'] and r['visibility'] == 'public'}
    old_public = {r['name']: r['type'] for r in old_decls if r['visibility'] == 'public'}
    ck('NineSelected historical public types unchanged', old_public == current_public)
    ops = [dict(tag=tag, before_start=i, before_end=j, after_start=a, after_end=b, before=before[i:j], after=after[a:b])
           for tag, i, j, a, b in difflib.SequenceMatcher(None, before, after, autojunk=False).get_opcodes() if tag != 'equal']
    forward, inverse = before, after
    for op in reversed(ops):
        forward = forward[:op['before_start']] + op['after'] + forward[op['before_end']:]
        inverse = inverse[:op['after_start']] + op['before'] + inverse[op['after_end']:]
    ck('NineSelected exact refactor forward', forward == after)
    ck('NineSelected exact refactor inverse', inverse == before)
    save('SIX_NINE_WHOLE_INVERSE.json', dict(before=pin(before), after=pin(after), before_text=before, after_text=after,
                                           regions=ops, forward_exact=forward == after, inverse_exact=inverse == before,
                                           qualification='UNINVOKED_DRAFT_REFACTOR_REUSES_SHARED_PHASE5_SUPPLIER_PUBLIC_TYPES_UNCHANGED'))

api = dict(schema='p196-six-tail-source-api-v1', status='SOURCE_ONLY_NATIVE_PENDING', own=own, called=called,
           whole_sources=whole, prints=prints,
           counts=dict(own=len(own), called=len(called), whole_sources=len(whole), prints=len(prints)),
           qualification=dict(same_actual_rows=True, same_caps_base=True, actual_omitted_suffixes=True,
                              distinct_next_base_preserved=True, author_native_calls=0, physical_query_calls=0))
save('COMPLETE_API.json', api)
limits = dict(wall_seconds=1200, address_space_bytes=6442450944, max_heartbeats=8000000)
projection = dict(schema='p196-six-tail-native-projection-v1', status='WAITING_FOR_TWO_EXACT_SIX_PHASE5_ORIGINALS',
                  scope=dict(subjects=3, pending_imports=2, accepted_originals=len(accepted), modules=len(order), audits=len(prints)),
                  subjects=[dict(module=s['module'], source=s['pin'], path=s['local_source']) for s in subjects],
                  pending_dependencies=[dict(module=m, source=sm[m]['pin'], path=sm[m]['local_source'],
                                             status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING_RUNTIME_OWNS') for m in sorted(pending)],
                  accepted_rows=accepted, dependency_order=order,
                  complete_import_map={m: graph[m] for m in order}, prints=prints, limits=limits,
                  author_native_calls=0, accepted_source_replays=0)
save('NATIVE_PROJECTION.json', projection)
ao = []
def av(module):
    if module == 'Std' or module in ao:
        return
    for dep in graph[module]:
        av(dep)
    ao.append(module)
av(subjects[0]['module'])
save('ALGEBRA_NATIVE_PROJECTION.json', dict(schema='p196-six-tail-algebra-native-projection-v1', status='READY_FOR_RUNTIME_FIRST_ORIGINAL',
    scope=dict(subjects=1, accepted_originals=len(ao)-1, modules=len(ao), audits=10),
    subject=dict(module=subjects[0]['module'], source=subjects[0]['pin'], path=subjects[0]['local_source']),
    dependency_order=ao, complete_import_map={m: graph[m] for m in ao},
    accepted_rows=[rows[m] for m in ao if m != subjects[0]['module']],
    prints=[p for p in prints if p['module'] == subjects[0]['module']], limits=limits))
save('SOURCE_INDEX.json', dict(schema='p196-six-tail-source-index-v1', sources=[
    dict(module=s['module'], source=s['pin'], path=s['path'], local_source=s['local_source'],
         imports=[dict(module=m, source=sm[m]['pin'] if m != 'Std' else None) for m in graph[s['module']]]) for s in subjects]))
save('ARGUMENT.json', dict(status='SOURCE_ONLY_NATIVE_PENDING',
    early_entry='Same caps, allowed base and width>=6; actual initial prefix[17,3,6,10,6,y].',
    four_thirteen='Actual phase0..2 transport for y4/13 yields phase3 fifth6+b. The actual phase3 cut4 is one by SixPhase5, but its quotient is(6+b+d)/10=0 for binary b,d.',
    seven='Actual phase0..4 transport for y7 yields phase5[7,10,8,10+2*b+d]. Its actual phase5 cut3 is zero by SixPhase5, but the fourth coefficient is at least10, making that quotient positive.',
    late_consumer='The accepted actual late bound<=13 and the new same-row exclusions give next sixth<=12 and distinct exclusions4/7. The nextBase row is not identified with a different base.',
    nine='The phase3 cut4 premise of accepted LowNine828f is now supplied by SixPhase5. The resulting exact actual cuts and phase3/4/5 prefixes are retained.',
    pending='The two SixPhase5 sources are interface-closed but their first originals belong to Runtime. No accepted source is replayed, no query or graph is evaluated.'))
report = dict(status='PASS' if all(c['pass_'] for c in checks) else 'FAIL', passed=sum(c['pass_'] for c in checks),
              failed=sum(not c['pass_'] for c in checks), checks=checks)
save('COMPARISON.json', report)
assert report['failed'] == 0, [c for c in checks if not c['pass_']]
shutil.copyfile(Path(__file__), P / 'AUTHOR_CHECKER.py')
files = {str(f.relative_to(P)): pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json', 'HANDOFF.json']}
index = save('INDEX.json', dict(schema='p196-six-tail-index-v1', files=files))
handoff = save('HANDOFF.json', dict(schema='p196-six-tail-handoff-v1', status='SOURCE_INTERFACE_CLOSED_NATIVE_PENDING',
    index=index, api=pin((P/'COMPLETE_API.json').read_bytes()), comparison=pin((P/'COMPARISON.json').read_bytes()),
    native_projection=pin((P/'NATIVE_PROJECTION.json').read_bytes()), sources=projection['subjects'],
    scope=projection['scope'], counts=api['counts'], checks=report['passed'], native_owner='runtime_setup'))
print(json.dumps(dict(handoff=handoff, index=index, api=pin((P/'COMPLETE_API.json').read_bytes()),
                     sources=projection['subjects'], scope=projection['scope'], counts=api['counts'], checks=report['passed']), indent=2))
