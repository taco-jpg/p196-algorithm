#!/usr/bin/env python3
"""Bounded saved-source review. Does not invoke Lean, author code, or a controller."""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/uniform-one-small-return-full-independent-review195')
CANDIDATE = Path('/workspace/scratch/cap-one-small-return-full-source195')
PACKET = CANDIDATE / 'packet'
records = []

def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'mode': '100644'}

def check(name, condition, evidence=None):
    row = {'id': name, 'pass': bool(condition)}
    if evidence is not None:
        row['evidence'] = evidence
    records.append(row)

def read(name):
    return (PACKET / name).read_text()

def js(name):
    return json.loads(read(name))

def tokens(text):
    return re.findall(r"[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+|:=|[^\s]", text)

def inherited_type_tokens(text):
    # These are the three exact transparent abbreviations in the retained History24 source.
    text = re.sub(r'\bQ U L\b', 'nextColumns (nextColumns (nextColumns U L) L) L', text)
    text = re.sub(r'\bR U L\b', 'nextColumns (nextColumns U L) L', text)
    text = re.sub(r'\bT U L\b', 'nextColumns U L', text)
    bound = re.match(r'∀ ([A-Za-z_][A-Za-z_0-9]*),', text)
    if bound:
        variable = bound.group(1)
        text = re.sub(r'\b' + re.escape(variable) + r'\b', '_bound', text)
    return tokens(text)

def unwrap(text):
    text = text.strip()
    while text.startswith('('):
        depth = 0
        last = -1
        for last, char in enumerate(text):
            if char == '(':
                depth += 1
            elif char == ')':
                depth -= 1
            if depth == 0:
                break
        if last != len(text) - 1:
            break
        text = text[1:-1].strip()
    return text

def conjunction(text):
    text = unwrap(text)
    depth = 0
    for index, char in enumerate(text):
        if char in '([{':
            depth += 1
        elif char in ')]}':
            depth -= 1
        elif char == '∧' and depth == 0:
            return text[:index].strip(), text[index+1:].strip()
    raise ValueError('No outer conjunction: ' + text[:100])

def project(text, path):
    for step in path:
        text = conjunction(text)[step-1]
    return unwrap(text)

def declaration(source, name):
    start = source.index('theorem ' + name + '\n')
    end = source.index(':= by', start)
    header = source[start:end].rstrip()
    position = len('theorem ' + name)
    depth = 0
    colon = None
    for offset in range(position, len(header)):
        char = header[offset]
        if char in '([{':
            depth += 1
        elif char in ')]}':
            depth -= 1
        elif char == ':' and depth == 0:
            colon = offset
            break
    if colon is None:
        raise ValueError('No caller boundary: ' + name)
    telescope = header[:colon+1]
    body = source[end:]
    return header, telescope, header[colon+1:].strip(), body

def binder_records(telescope):
    out = []
    depth = 0
    begin = None
    for index, char in enumerate(telescope):
        if char in '([{':
            if depth == 0:
                begin = index
            depth += 1
        elif char in ')]}':
            depth -= 1
            if depth == 0 and begin is not None:
                group = telescope[begin+1:index]
                names, typ = group.split(':', 1)
                out.extend((name, typ.strip()) for name in names.split())
    return out

def git_tree(files):
    tree = {}
    for path, raw in files.items():
        node = tree
        parts = path.split('/')
        for part in parts[:-1]:
            node = node.setdefault(part, {})
        node[parts[-1]] = pin(raw)['git_blob_sha1']
    def digest(node):
        data = bytearray()
        for name in sorted(node, key=lambda n: n + ('/' if isinstance(node[n], dict) else '')):
            value = node[name]
            is_tree = isinstance(value, dict)
            sha = digest(value) if is_tree else value
            data.extend(('40000' if is_tree else '100644').encode() + b' ' + name.encode() + b'\0' + bytes.fromhex(sha))
        return hashlib.sha1(b'tree ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    return digest(tree)

raw_tree = json.loads((ROOT/'reference/CANDIDATE_RAW_TREE.json').read_text())
raw_commit = json.loads((ROOT/'reference/CANDIDATE_RAW_COMMIT.json').read_text())
raw_readback_commit = json.loads((ROOT/'reference/CANDIDATE_READBACK_RAW_COMMIT.json').read_text())
readback_raw = (ROOT/'reference/CANDIDATE_SOURCE_READBACK.json').read_bytes()
readback = json.loads(readback_raw)
publication = json.loads((CANDIDATE/'PUBLICATION_COMPLETE.json').read_text())
files = {p.relative_to(PACKET).as_posix(): p.read_bytes() for p in PACKET.rglob('*') if p.is_file()}
rows = {r['path']: r for r in raw_tree['tree'] if r['type'] == 'blob'}
check('candidate.raw.commit', raw_commit['sha'] == '81d066f782f35c0936efa12b0b99df2199e9aafc')
check('candidate.raw.tree', raw_commit['tree']['sha'] == '3ee4010a84ebfb31f79d89a7a2b3bb327c6ea4ce')
check('candidate.raw.parent', [r['sha'] for r in raw_commit['parents']] == ['204698c2c9c08f39f2d78ac776071584f0f8c23c'])
check('candidate.raw.packet.complete', not raw_tree['truncated'] and raw_tree['sha'] == 'fedcc9dcc2785ddfd1d5d7acd78cb0d0583682a5')
check('candidate.exact.33.files', len(files) == 33 and set(files) == set(rows))
for name, raw in sorted(files.items()):
    actual = pin(raw)
    row = rows[name]
    check('candidate.whole.' + name, actual['git_blob_sha1'] == row['sha'] and actual['bytes'] == row['size'] and row['mode'] == '100644', actual)
check('candidate.packet.reconstruction', git_tree(files) == raw_tree['sha'])
check('candidate.readback.whole', pin(readback_raw)['sha256'] == 'bf512ab1ba24d130d81f0bdb2b3bd9d12d0cd09d6a4fcbd0b7f4182ef9877245' and len(readback_raw) == 21835)
check('candidate.readback.commit.parent', raw_readback_commit['sha'] == '583d5662fe640d9fc1f788ffb7adec29e1a95822' and [r['sha'] for r in raw_readback_commit['parents']] == [raw_commit['sha']])
check('candidate.readback.current.body', readback['candidate']['commit'] == raw_commit['sha'] and readback['candidate']['packet_tree'] == raw_tree['sha'] and readback['file_count'] == 33 and readback['other_changes'] == 0)

expected_source_pins = {
 'source/OneEightLow111OneSmallReturnFull.lean': (33270, '9562dc96df6c6a9265bba46eb7474303dad9366b9e6e0d0507bf8a5a184781e1'),
 'source/OneEightLow111OneSmallReturnFullAudit.lean': (58414, '591ebd242bd76b34710c9a9005558df491dc01e9b0ab00eddd25d6f27f09ee74'),
 'source/SeventeenOneU26OneLow111OneSmallReturn.lean': (55090, '6f02fd5092202a556952846eb5bcca172409c3a64b3aeaa7ac8435bc58282286'),
 'source/SeventeenOneU26OneLow111OneSmallReturnAudit.lean': (79069, '6f953379fe981cb151ac5d8d80c1d321db43ef3b10854d138c8c444a4c2987ae')}
interfaces = js('PUBLIC_INTERFACES.json')['interfaces']
inverses = js('EXACT_PARENT_INVERSES.json')['inverses']
check('four.current.interface.files', [r['file'] for r in interfaces] == list(expected_source_pins))
check('four.parent.inverse.files', [r['file'] for r in inverses] == list(expected_source_pins))
headers = {}
caller_maps = {}
proofs = {}
interface_evidence = []
for number, (item, inverse) in enumerate(zip(interfaces, inverses)):
    name = item['file']
    source = read(name)
    parent = read(inverse['parent_file'])
    size, sha = expected_source_pins[name]
    check(name+'.fixed.identity', len(files[name]) == size and pin(files[name])['sha256'] == sha)
    groups = inverse['groups']
    check(name+'.four.scoped.groups', [g['name'] for g in groups] == ['imports_and_namespace','theorem_name_only','same_selected_exit_strengthening','proof_and_queries'])
    forward = parent
    for index, group in enumerate(groups):
        check(name+'.forward.unique.'+str(index), forward.count(group['before']) == 1)
        forward = forward.replace(group['before'], group['after'], 1)
    check(name+'.whole.forward.inverse', forward == source)
    reverse = source
    for index, group in reversed(list(enumerate(groups))):
        check(name+'.reverse.unique.'+str(index), reverse.count(group['after']) == 1)
        reverse = reverse.replace(group['after'], group['before'], 1)
    check(name+'.whole.reverse.inverse', reverse == parent)
    hdr, tel, result, proof = declaration(source, item['endpoint'])
    parent_name = re.search(r'^theorem\s+(\S+)', groups[1]['before']).group(1)
    parent_hdr, parent_tel, parent_result, parent_proof = declaration(parent, parent_name)
    callers = binder_records(tel)
    parent_callers = binder_records(parent_tel)
    check(name+'.actual.complete.header', hdr == item['whole_header'])
    check(name+'.actual.complete.telescope', tel == item['caller_telescope'])
    check(name+'.arity', len(callers) == (31 if number < 2 else 50))
    check(name+'.every.caller.exact', callers == parent_callers)
    check(name+'.full.type.inverse', hdr.replace(groups[2]['after'], groups[2]['before'], 1).replace(item['endpoint'], parent_name, 1) == parent_hdr)
    check(name+'.selected.old.body.once', parent_hdr.count(item['same_selected_exit_old_body']) == 1 and hdr.count(item['same_selected_exit_old_body']) == 1)
    check(name+'.selected.body.exact.left.conjunct', tokens(groups[2]['after']) == tokens('(' + item['same_selected_exit_old_body'] + ') ∧ ' + item['added_selected_exit_conclusion']))
    check(name+'.one.public.theorem', len(re.findall(r'^theorem ', source, re.M)) == 1)
    check(name+'.no.new.axiom.hole', not re.search(r'\b(sorry|admit|axiom|unsafe)\b', source))
    check(name+'.no.native.query.execution', len(re.findall(r'^#check ', source, re.M)) == 0 and len(re.findall(r'^#print axioms ', source, re.M)) == (2 if item['literal'] else 1))
    if item['literal']:
        check(name+'.global.namespace.balanced', not re.search(r'^(namespace|end)\b', source, re.M))
    else:
        opened = re.findall(r'^namespace (\S+)', source, re.M)
        ended = re.findall(r'^end (\S+)', source, re.M)
        check(name+'.namespace.balanced', opened == ended and len(opened) == 1)
    headers[name] = hdr
    caller_maps[name] = dict(callers)
    proofs[name] = proof
    interface_evidence.append({'file': name, 'endpoint': item['endpoint'], 'arity': len(callers),
        'caller_names': [n for n,t in callers], 'whole_header': hdr,
        'selected_old_body': item['same_selected_exit_old_body'],
        'selected_new_conclusion': item['added_selected_exit_conclusion'],
        'parent_header_identity': pin(parent_hdr), 'current_header_identity': pin(hdr)})

supplier_rows = [
 ('reference/Q1/OneEightLow111OneImmediateReturn.lean', 'same_low111_one_q_one_base_at_most_two', False),
 ('reference/Q2/OneEightLow111OneTwoBoundedReturn.lean', 'same_low111_one_q_two_bounded_return', False),
 ('reference/Q1/OneEightLow111OneImmediateReturnAudit.lean', 'literal_same_low111_one_q_one_base_at_most_two', True),
 ('reference/Q2/OneEightLow111OneTwoBoundedReturnAudit.lean', 'literal_same_low111_one_q_two_bounded_return', True)]
supplier_headers = [declaration(read(f), n) for f,n,literal in supplier_rows]
for (file, name, literal), (header, telescope, result, proof) in zip(supplier_rows,supplier_headers):
    check('supplier.'+name+'.26.callers', len(binder_records(telescope)) == 26)
check('supplier.q1.q2.named.callers.exact', binder_records(supplier_headers[0][1]) == binder_records(supplier_headers[1][1]))
check('supplier.q1.q2.literal.callers.exact', binder_records(supplier_headers[2][1]) == binder_records(supplier_headers[3][1]))
for item in interfaces:
    offset = 2 if item['literal'] else 0
    q1 = re.sub(r'\bi\b', 'exit', supplier_headers[offset][2])
    q2 = re.sub(r'\bi\b', 'exit', supplier_headers[offset+1][2])
    expected = '(U (exit+1)=1 → carry U (L-(exit+2))=1 → (' + q1 + ') ∧ (' + q2 + '))'
    check(item['file']+'.complete.supplier.result.substitution', tokens(expected) == tokens(item['added_selected_exit_conclusion']))

generic_name = interfaces[0]['file']
actual_name = interfaces[2]['file']
supplier_names = [
 'P196.Research.OneEightLow111OneImmediateReturn.same_low111_one_q_one_base_at_most_two',
 'P196.Research.OneEightLow111OneTwoBoundedReturn.same_low111_one_q_two_bounded_return']
expected_arguments = 'P U W L exit hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall selectedFuture data.2.2.2.2.1 hOne hHigh'.split()
projection_line = '  have selected := data.2.2.2.2.2.2.1 exit data.1 (Nat.le_refl exit)\n  have selectedFuture : FutureBoundary (nextColumns (nextColumns (nextColumns U L) L) L) L exit :=\n    selected.1.2.2'
for item, inverse in [(interfaces[0], inverses[0]), (interfaces[2], inverses[2])]:
    name = item['file']
    proof = proofs[name]
    parent = read(inverse['parent_file'])
    check(name+'.single.parent.selection', proof.count('  have previous := ') == 1 and proof.count('obtain ⟨j,prior,exits⟩') == 1 and proof.count('obtain ⟨exit,oldData⟩') == 1)
    check(name+'.retains.parent.first.result', 'refine ⟨previous.1,?_⟩' in proof and 'refine ⟨j,prior,?_⟩' in proof and 'refine ⟨exit,oldData,?_⟩' in proof)
    check(name+'.data.projection.exact', 'have data := oldData.1.1' in proof)
    data = project(item['same_selected_exit_old_body'], [1,1])
    check(name+'.actual.exit.ports.projection', tokens(project(data,[2,2,2,2,1])) == tokens('OneEightLow111ExitPorts P U W L exit'))
    interval = project(data,[2,2,2,2,2,2,1])
    check(name+'.actual.inclusive.interval', tokens(interval).index('≤') >= 0 and interval.startswith('∀ k, j+3≤k → k≤exit →') and 'OneEightLow111CompleteState A P U V W L k' in interval)
    check(name+'.actual.lower.endpoint.projection', tokens(project(data,[1])) == tokens('j+3≤exit'))
    check(name+'.reused.future.projection.whole', projection_line in proof and projection_line in parent)
    for endpoint in supplier_names:
        match = re.search(r'  · exact '+re.escape(endpoint)+r'\s+([^\n]+)\n      ([^\n]+)', proof)
        args = (match.group(1)+' '+match.group(2)).split() if match else []
        check(name+'.26.arguments.'+endpoint, args == expected_arguments, {'arguments': args})
    parent_endpoint = 'P196.Research.' + ('OneEightLow111OneUpperEntryFull.same_complete_phase_b_one_eight_one_upper_entry' if name == generic_name else 'SeventeenOneU26OneLow111OneUpperEntry.same_u26_one_phase_b_one_eight_one_upper_entry')
    call = proof.split('have previous := '+parent_endpoint,1)[1].split('  refine ⟨previous.1',1)[0].split()
    expected_parent_args = list(caller_maps[name]) + ([] if name == generic_name else 'h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40'.split())
    check(name+'.complete.parent.arguments', call == expected_parent_args)
    check(name+'.new.guards.returned', 'intro hOne hHigh' in proof and 'constructor' in proof and 'intro hQ' not in proof)
    caller = caller_maps[name]
    source_supplier_callers = dict(binder_records(supplier_headers[0][1]))
    direct = [n for n in expected_arguments[:22] if n not in ['exit','hP0']]
    for arg in direct:
        check(name+'.direct.supplier.type.'+arg, inherited_type_tokens(caller[arg]) == inherited_type_tokens(source_supplier_callers[arg]))

actual_proof = proofs[actual_name]
actual_parent = read(inverses[2]['parent_file'])
head_begin = '  have head := folded_emission_overflow A V 0 hA.1 hGrowA'
head_end = '\n  intro phaseB exitFourteen nextFourteen'
head_block = actual_proof[actual_proof.index(head_begin):actual_proof.index(head_end)]
check('actual.same.head.derivation', head_block in actual_parent)
check('actual.no.head.caller.addition', 'hP0' not in caller_maps[actual_name])
check('generic.existing.head.caller', tokens(caller_maps[generic_name]['hP0']) == tokens('P 0=10'))
check('actual.exact.twelve.returned.guards', '  intro h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40\n' in actual_proof)
check('actual.exact.five.returned.guards', '  intro q4215 q4415 u4 q483 q4910\n' in actual_proof)
check('actual.same.j.selected.after.five', 'obtain ⟨j,prior,exits⟩ := previous.2 q4215 q4415 u4 q483 q4910' in actual_proof)
check('actual.complete.low.guard.result.not.premise', all(n not in caller_maps[actual_name] for n in ['h28','q4215','hOne','hHigh']))
for src_item,audit_item in [(interfaces[0],interfaces[1]),(interfaces[2],interfaces[3])]:
    endpoint = 'P196.Research.' + src_item['file'].split('/')[-1].removesuffix('.lean') + '.' + src_item['endpoint']
    audit_proof = proofs[audit_item['file']]
    arguments = audit_proof.split('  exact '+endpoint,1)[1].split('\n\n#print',1)[0].split()
    check(audit_item['file']+'.complete.direct.application', arguments == list(caller_maps[src_item['file']]))
    query_lines = re.findall(r'^#print axioms (.+)$', read(audit_item['file']), re.M)
    check(audit_item['file']+'.both.exact.axiom.queries', query_lines == [endpoint,audit_item['endpoint']])

previous_q2 = (ROOT/'reference/OneEightLow111OneTwoReturn.lean').read_bytes()
check('q1.transitive.import.body.identity', pin(previous_q2)['sha256'] == '9c8f90dc38b8e7f4d786f01fff7b637025d2fe0dd3b5f87e9e5e5a0d791b9bd7' and len(previous_q2) == 7950)
check('q1.transitive.import.edge', previous_q2.decode().splitlines()[0] == 'import OneEightLow111OneImmediateReturn' and read('reference/Q2/OneEightLow111OneTwoBoundedReturn.lean').splitlines()[0] == 'import OneEightLow111OneTwoReturn')
history24 = (ROOT/'reference/SeventeenOneHistory24.lean').read_bytes()
check('inherited.alias.source.identity', len(history24) == 12690 and pin(history24)['sha256'] == 'd62ca0f11ab72ae2a5e2339ba539e923dc79cc3b911cee6a7e347877b8f9c288')
check('inherited.alias.definitions.exact', re.findall(r'^abbrev [TRQ] .*$',history24.decode(),re.M) == [
    'abbrev T (U : Nat → Nat) (L : Nat) := nextColumns U L',
    'abbrev R (U : Nat → Nat) (L : Nat) := nextColumns (T U L) L',
    'abbrev Q (U : Nat → Nat) (L : Nat) := nextColumns (R U L) L'])
check('generic.exact.import.edges', re.findall(r'^import (.+)$',read(generic_name),re.M) == ['OneEightLow111OneUpperEntryFull','OneEightLow111OneTwoBoundedReturn'])
check('actual.exact.import.edges', re.findall(r'^import (.+)$',read(actual_name),re.M) == ['SeventeenOneU26OneLow111OneUpperEntry','OneEightLow111OneSmallReturnFull'])

parent_peer = js('reference/ParentPeer/INDEPENDENT_SOURCE_REVIEW.json')
q1_peer = js('reference/Q1Peer/INDEPENDENT_SOURCE_REVIEW.json')
q2_peer = js('reference/Q2Peer/INDEPENDENT_SOURCE_REVIEW.json')
check('parent.peer.source.only.reused', parent_peer['status'] == 'PASS_SOURCE_ONLY_CURRENT_OFFLINE' and parent_peer['source_or_audit_correction_requested'] == 0)
for row in parent_peer['candidate']['files']:
    filename = row['file'].split('/')[-1]
    actual = pin(files['reference/Parent/'+filename])
    check('parent.peer.complete.binding.'+filename, all(actual[k] == row[k] for k in ['bytes','sha256','git_blob_sha1']))
check('q1.peer.source.only.reused', q1_peer['status'] == 'PASS_INDEPENDENT_SOURCE_REVIEW_SOURCE_ONLY' and q1_peer['counts']['current_failures'] == 0)
for key in ['source','audit']:
    row = q1_peer['candidate'][key]
    filename = row['file'].split('/')[-1]
    actual = pin(files['reference/Q1/'+filename])
    check('q1.peer.complete.binding.'+key, all(actual[k] == row[k] for k in ['bytes','sha256','git_blob_sha1']))
check('q2.root.peer.source.only.reused', q2_peer['status'] == 'PASS_SOURCE_ONLY_UNCOMPILED' and q2_peer['failed_checks'] == 0)
for key,filename in [('source','OneEightLow111OneTwoBoundedReturn.lean'),('audit','OneEightLow111OneTwoBoundedReturnAudit.lean')]:
    row = q2_peer[key]
    actual = pin(files['reference/Q2/'+filename])
    check('q2.root.peer.complete.binding.'+key, all(actual[k] == row[k] for k in ['bytes','sha256']))
check('q2.root.peer.identity', js('reference/Q2Peer/SOURCE_READBACK.json')['candidate']['commit'] == '23ac34766b6fa7878332755e5f5b309a3361b05e')
scope = js('SOURCE_SCOPE.json')
check('current.source.only.no.admission', scope['native_acceptance'] is False and scope['new_object'] is None and scope['new_native'] == 0 and scope['caller_premises_added'] == 0)
check('current.same.witness.scope', scope['same_witnesses'] == ['A','P','U','V','W','L','j','exit'])
check('current.retains.original.guard.scope', scope['actual_original_guards'] == {'outer':12,'nested':5,'all_retained':True})

report = {'schema':'p196-independent-small-return-current-data195-v1',
          'status':'PASS' if all(r['pass'] for r in records) else 'FAIL',
          'passed':sum(r['pass'] for r in records), 'failed':sum(not r['pass'] for r in records),
          'records':records, 'author_suite_runs':0, 'historical_suite_runs':0,
          'native_runs':0, 'control_approval':False}
out = ROOT/'INDEPENDENT_DATA.json'
if out.exists():
    raise RuntimeError('Refusing to overwrite a prior DATA execution')
out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
(ROOT/'INDEPENDENT_INTERFACES.json').write_text(json.dumps({'schema':'p196-independent-small-return-exact-interface195-v1','interfaces':interface_evidence},ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':report['status'],'passed':report['passed'],'failed':report['failed'],
                  'failed_ids':[r['id'] for r in records if not r['pass']], 'report':pin(out.read_bytes())}))
