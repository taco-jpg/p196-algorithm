from pathlib import Path
import hashlib
import json
import re
import shutil

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/root_cp259_selection_peer'
P = D / 'packet'
P.mkdir(parents=True, exist_ok=True)
PREFIX = 'P196.W20ScalarT240.'

def pin(value):
    b = value if isinstance(value, bytes) else value.encode()
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def save(path, value):
    p = P / path
    p.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(value, ensure_ascii=False, indent=2) + '\n'
    p.write_text(text)
    return pin(text)

primary = {
    'Terminal9FourFourteenSmallAlgebra': '9d3607217e6e76857ce39648669167ce64564639',
    'Terminal9FourFourteenSmallActual': '7f5e8531503cd546f50efaa4b744411e5b6f8aab',
    'Terminal5TwelveTwoSixAlgebra': '2d2436439595d3c52123884907cd607682a886a4',
    'Terminal5TwelveTwoSixActual': 'c212f49fb72ab68ce31558e1ca4f36b911adb9a1',
    'Terminal9FourFourteenClosed': 'f63a081d8af31704c48b8e8433856641c0117584',
    'Terminal5TwelveClosed': '5b49ef70727a10495f4f9ed33b19ef1db1c0e47c',
}
supplemental = {
    'Terminal5ElevenSmallSixthActual': '3daf3ce70aa0975e63341908f82389ba7186f33c',
    'Terminal5TwelveFourteenSmallActual': 'a0c7fd251345cd1ed779d3e977856209d51f47a4',
}
locations = {n: R / 'root_pending/checkpoint259/source/P196/W20ScalarT240' / (n + '.lean')
             for n in primary | supplemental}
refbase = R / 'semantic_pending/phase17_pair_profile_decidable_repair/packet/reference/P196/W20ScalarT240'
for n in ['Spec', 'ColumnNormalization', 'OuterHead', 'ActualPrefixForward', 'Terminal76BoundaryAlgebra']:
    locations[n] = refbase / (n + '.lean.txt')
locations.update({
    'Terminal17PairProfileAlgebra': R / 'semantic_pending/phase17_pair_profile_decidable_repair/source/P196/W20ScalarT240/Terminal17PairProfileAlgebra.lean',
    'Terminal17PairProfileActual': R / 'semantic_pending/phase17_pair_profile/source/P196/W20ScalarT240/Terminal17PairProfileActual.lean',
    'Terminal9TwelveThirdProfile': R / 'frontier_pending/phase9_twelve_third_repair/Terminal9TwelveThirdProfile.lean',
    'Terminal11SevenFutureActual': R / 'frontier_pending/phase11_seven_future/Terminal11SevenFutureActual.lean',
    'Terminal5ThreeNineForcedProfile': R / 'root_pending/checkpoint255/source/P196/W20ScalarT240/Terminal5ThreeNineForcedProfile.lean',
    'Terminal5ThreeNineSixthAlgebra': R / 'root_pending/checkpoint256/source/P196/W20ScalarT240/Terminal5ThreeNineSixthAlgebra.lean',
    'Terminal5ThreeNineSixthActual': R / 'root_pending/checkpoint256/source/P196/W20ScalarT240/Terminal5ThreeNineSixthActual.lean',
    'Terminal9FourNineSmallAlgebra': R / 'root_pending/checkpoint257/source/P196/W20ScalarT240/Terminal9FourNineSmallAlgebra.lean',
    'Terminal9FourThirteenActual': R / 'root_pending/checkpoint258/source/P196/W20ScalarT240/Terminal9FourThirteenActual.lean',
    'Terminal9FourNineThirteenActual': R / 'root_pending/checkpoint258/source/P196/W20ScalarT240/Terminal9FourNineThirteenActual.lean',
    'Terminal5ElevenSmallSixthAlgebra': R / 'root_pending/checkpoint258/source/P196/W20ScalarT240/Terminal5ElevenSmallSixthAlgebra.lean',
    'Terminal5TwelveFourteenSmallAlgebra': R / 'root_pending/checkpoint258/source/P196/W20ScalarT240/Terminal5TwelveFourteenSmallAlgebra.lean',
})
called_names = {
    'Spec': ['capsB', 'edgeB', 'scalarCarry'],
    'ColumnNormalization': ['highCarryAt', 'highCarryAt_eq', 'edge_ports'],
    'OuterHead': ['caps_head_data'],
    'ActualPrefixForward': ['forwardPrefix', 'caps_forward_prefix'],
    'Terminal76BoundaryAlgebra': ['step'],
    'Terminal17PairProfileAlgebra': ['PairProfile'],
    'Terminal17PairProfileActual': ['caps_phase17_pair_profile'],
    'Terminal9TwelveThirdProfile': ['ThirdProfile', 'caps_phase9_512_third_profile'],
    'Terminal11SevenFutureActual': ['caps_phase11_17_third_six'],
    'Terminal5ThreeNineForcedProfile': ['caps_phase5_71039_forced_profile'],
    'Terminal5ThreeNineSixthAlgebra': ['row6', 'row7', 'row8', 'row9', 'SixthResult'],
    'Terminal5ThreeNineSixthActual': ['caps_phase5_71039_sixth_profile'],
    'Terminal9FourNineSmallAlgebra': ['highTwo'],
    'Terminal9FourThirteenActual': ['caps_phase9_5121413_excluded'],
    'Terminal9FourNineThirteenActual': ['caps_phase9_512149_up_to_thirteen_excluded'],
    'Terminal5ElevenSmallSixthAlgebra': ['BridgeGate', 'bridge_certificate'],
    'Terminal5TwelveFourteenSmallAlgebra': ['Cases', 'ImageGate', 'image_certificate'],
}

checks = []
def ck(name, condition):
    checks.append({'name': name, 'pass': bool(condition)})

def parse(text, module, path, wanted=None):
    namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
    starts = list(re.finditer(r'^(?P<mods>(?:(?:private|noncomputable|protected) )*)(?P<kind>theorem|def|abbrev|structure|instance)\b(?P<tail>[^\n]*)', text, re.M))
    result = []
    anon = 0
    for i, m in enumerate(starts):
        kind = m.group('kind')
        if kind == 'instance':
            anon += 1
            name = '@source_instance_' + str(anon)
        else:
            name = re.match(r'\s+([A-Za-z0-9_]+)', m.group('tail')).group(1)
        if wanted is not None and name not in wanted:
            continue
        end = starts[i + 1].start() if i + 1 < len(starts) else len(text)
        block = text[m.start():end]
        stop = re.search(r'^(?:#print axioms|end\b|/--|/-!)', block, re.M)
        if stop:
            block = block[:stop.start()]
        block = block.rstrip()
        end = m.start() + len(block)
        sep = re.search(r' where\n' if kind == 'structure' else r'\s+:=', block)
        assert sep, (module, name, block[:100])
        record = {'module': module, 'name': name, 'qualified_name': None if kind == 'instance' else namespace + '.' + name,
                  'source_scoped_id': module + ':' + name, 'kind': kind,
                  'visibility': 'private' if 'private' in m.group('mods') else 'public',
                  'source_file': path, 'source': pin(text),
                  'span': {'char_start': m.start(), 'char_end': end,
                           'byte_start': len(text[:m.start()].encode()), 'byte_end': len(text[:end].encode())},
                  'full': block, 'type': block[:sep.start()], 'separator': sep.group(), 'body': block[sep.end():]}
        for field in ['full', 'type', 'body']:
            record[field + '_pin'] = pin(record[field])
        result.append(record)
    if wanted is not None:
        assert set(wanted) == {r['name'] for r in result}, (module, set(wanted) - {r['name'] for r in result})
    return namespace, result

whole = []
own = []
extra = []
called = []
prints = []
for name, local in locations.items():
    text = local.read_text()
    role = 'primary' if name in primary else 'supplementary' if name in supplemental else 'reference'
    path = ('source' if role != 'reference' else 'reference') + '/P196/W20ScalarT240/' + name + '.lean.txt'
    target = P / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text)
    module = PREFIX + name
    ns, records = parse(text, module, path, None if role != 'reference' else called_names[name])
    record = {'module': module, 'namespace': ns, 'role': role, 'path': path, 'local_source': str(local),
              'pin': pin(text), 'source_text': text, 'imports': re.findall(r'^import (\S+)$', text, re.M)}
    whole.append(record)
    if role == 'primary':
        own.extend(records)
    elif role == 'supplementary':
        extra.extend(records)
    else:
        called.extend(records)
    if role != 'reference':
        prints.extend({'module': module, 'qualified_name': ns + '.' + m.group(1), 'command': m.group()}
                      for m in re.finditer(r'^#print axioms (\S+)$', text, re.M))
sm = {s['module']: s for s in whole}
for s in whole:
    ck(s['module'] + ' exact full source copy', pin((P / s['path']).read_bytes()) == s['pin'])
for name, expected in (primary | supplemental).items():
    s = sm[PREFIX + name]
    ck(name + ' exact requested blob', s['pin']['git_blob'] == expected)
    ck(name + ' no proof holes or added axioms', re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s', s['source_text'], re.M) is None)
    ck(name + ' no evaluator directives', re.search(r'\bnative_decide\b|^#(?:eval|reduce)', s['source_text'], re.M) is None)
    ck(name + ' direct imports have complete texts', all(m == 'Std' or m in sm for m in s['imports']))
for r in own + extra + called:
    text = sm[r['module']]['source_text']
    sp = r['span']
    ck(r['source_scoped_id'] + ' complete character span', text[sp['char_start']:sp['char_end']] == r['full'])
    ck(r['source_scoped_id'] + ' complete UTF8 byte span', text.encode()[sp['byte_start']:sp['byte_end']].decode() == r['full'])
    ck(r['source_scoped_id'] + ' exact type/body decomposition', r['type'] + r['separator'] + r['body'] == r['full'])
    for field in ['full', 'type', 'body']:
        ck(r['source_scoped_id'] + ' ' + field + ' pin', pin(r[field]) == r[field + '_pin'])

def txt(name):
    return sm[PREFIX + name]['source_text']

selection = '(k=0 ∧ c=1) ∨ (k=2 ∧ c=1) ∨ (k=5 ∧ c=0) ∨ (k=7 ∧ c=0)'
ck('Selection exact four alternatives', selection in txt('Terminal9FourFourteenSmallAlgebra'))
ck('Fourteen gate has nine separate binary arguments', '(a b c d e f g h i : Fin 2)' in txt('Terminal9FourFourteenSmallAlgebra'))
ck('Fourteen gate retains all three true cut premises', all(s in txt('Terminal9FourFourteenSmallAlgebra') for s in [
    'highTwo (row11 p a b) 3 c.val=0', 'highTwo (row13 p a b c d) 2 e.val=0',
    'highTwo (row15 p a b c d e f) 2 g.val=1']))
small = txt('Terminal9FourFourteenSmallActual')
for phase, before, after in [(9,5,5),(10,5,5),(11,5,5),(12,5,4),(13,4,4),(14,4,4),(15,4,4),(16,4,3),(17,3,3)]:
    ck('Fourteen actual phase ' + str(phase) + ' exact crop', re.search(
        r'\b' + str(phase) + r' \(by decide\) ' + str(before) + r' \(by decide\) \w+ ' + str(after) + r' \(by decide\)', small) is not None)
ck('Fourteen selection rewrites same row coefficient and suffix recurrence', 'rw [←val17_1,←carry17]' in small and 'exact h17' in small)
ck('Fourteen conditional assumption explicit', '(h17 : Selection ((rows.getD (base+17) []).getD 1 0)' in small)
closed = txt('Terminal9FourFourteenClosed')
ck('Selection wrapper coefficient bounded by same actual edge', 'ports.2.2.1 _ (List.mem_of_mem_take (by rw [entry]; simp))' in closed)
ck('Selection wrapper uses exact same-row phase17 theorem', 'width rows hc base hb hw _ kb entry' in closed)
ck('Selection wrapper retains required actual head', '(hhead : (rows.getD (base+17) []).take 1=[10])' in closed)
ck('Selection wrapper does not equate distinct base rows', 'rows.getD ((base+80)' not in closed and 'rows.getD (base+80)' not in closed)
two = txt('Terminal5TwelveTwoSixActual')
for phase, before, after in [(5,6,6),(6,6,6),(7,6,6),(8,6,5),(9,5,5)]:
    ck('TwoSix actual phase ' + str(phase) + ' exact crop', re.search(
        r'\b' + str(phase) + r' \(by decide\) ' + str(before) + r' \(by decide\) \w+ ' + str(after) + r' \(by decide\)', two) is not None)
ck('TwoSix preserves explicit phase17 selection premise', '(h17 : Terminal9FourFourteenSmall.Selection' in two)
ck('TwoSix handles both image branches', 'rcases image with h13 | h14' in two and 'h14.2 (q9.trans h14.1) h17' in two)
ck('TwoSix finite image preserves actual fifth8/9/10 alternatives', all(s in txt('Terminal5TwelveTwoSixAlgebra') for s in [
    'q.take 4=[5,12,14,13]', 'q.getD 4 0=8 ∨ q.getD 4 0=9 ∨ q.getD 4 0=10']))
twelve = txt('Terminal5TwelveClosed')
ck('Twelve wrapper obtains phase17 head from actual forced profile', 'q17⟩' in twelve and 'caps_phase5_71039_forced_profile' in twelve)
ck('Twelve wrapper discharges h17 on same witness', 'caps_phase17_selection_of_head width rows hc base hb hw2 q17' in twelve)
ck('Final sixth cover is exactly3/4/7..9', 'm=3 ∨ m=4 ∨ (7≤m ∧ m≤9)' in twelve)
ck('Final wrapper retains width6', '(hw : 6≤width)' in twelve)
for n in ['Terminal9FourFourteenSmallActual','Terminal5TwelveTwoSixActual',
          'Terminal5ElevenSmallSixthActual','Terminal5TwelveFourteenSmallActual']:
    s = txt(n)
    ck(n + ' actual cuts use same suffix scalar', 'scalarCarry (base+' in s and 'highCarryAt_eq q scalar (i+1) hi' in s)
    ck(n + ' repaired getD hypotheses beta reduced before rewriting', 'dsimp only at h' in s)

# The two already accepted tactic repairs are supplementary, not extra mathematical assumptions.
for name, folder, count in [
    ('Terminal5ElevenSmallSixthActual','eleven_actual_first',1),
    ('Terminal5TwelveFourteenSmallActual','twelve_fourteen_actual_first',2)]:
    old = R / 'root_pending/checkpoint259/native' / folder / 'SOURCE.lean.txt'
    oldtext = old.read_text()
    newtext = txt(name)
    _, oldrows = parse(oldtext, PREFIX + name, 'history/' + folder + '/SOURCE.lean.txt')
    nowrows = [r for r in extra if r['module'] == PREFIX + name]
    ck(name + ' all declaration types preserved', [r['type'] for r in oldrows] == [r['type'] for r in nowrows])
    ck(name + ' only unavailable tactic replaced', oldtext.replace('  by_contra h\n', '  apply Classical.byContradiction\n  intro h\n') == newtext)
    ck(name + ' exact replacement count', oldtext.count('  by_contra h\n') == count)
    for leaf in ['SOURCE.lean.txt', 'RECEIPT.json', 'STDOUT.txt', 'STDERR.txt']:
        src = old.parent / leaf
        dest = P / 'history/rejected_tactic' / folder / leaf
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dest)

# Bind existing original receipts only. This checker contains no native invocation.
observations = []
for cp in ['checkpoint259','checkpoint260']:
    for receipt in sorted((R / 'root_pending' / cp / 'native').glob('*/RECEIPT.json')):
        j = json.loads(receipt.read_text())
        module = j.get('module')
        if module not in sm or module.rsplit('.',1)[-1] not in primary | supplemental:
            continue
        if j.get('source_git_blob') != sm[module]['pin']['git_blob']:
            continue
        source_file = receipt.parent / 'SOURCE.lean.txt'
        stdout_file = receipt.parent / 'STDOUT.txt'
        ck(module + ' receipt source pin', pin(source_file.read_bytes()) == sm[module]['pin'])
        ck(module + ' stdout digest', hashlib.sha256(stdout_file.read_bytes()).hexdigest() == j['stdout_sha256'])
        selectors = [p['qualified_name'] for p in prints if p['module'] == module]
        out = stdout_file.read_text()
        if j['status'] == 'PASS':
            ck(module + ' PASS process exit0', j.get('exit_code') == 0)
            ck(module + ' exact audit count', j['axiom_prints'] == len(selectors))
            ck(module + ' every selector present', all(n in out for n in selectors))
            ck(module + ' no rejected axioms', 'sorryAx' not in out)
        records = {}
        for leaf in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']:
            src = receipt.parent / leaf
            dest = P / 'native_observations' / cp / receipt.parent.name / leaf
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src,dest)
            records[leaf] = pin(src.read_bytes())
        observations.append({'module': module, 'source': sm[module]['pin'], 'status': j['status'],
                             'elapsed_seconds': j.get('elapsed_seconds'), 'files': records,
                             'original_receipt': str(receipt)})

phase17 = R / 'runtime_pending/actual_continuation/phase17_pair_profile_decidable_repair'
for leaf in ['AUTHENTICATION.json','ACCEPTED_ORIGINALS.json']:
    dest = P / 'history/reused_phase17' / leaf
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(phase17 / leaf,dest)
pa = json.loads((phase17 / 'AUTHENTICATION.json').read_text())
for outcome in pa['source_outcomes']:
    ck(outcome['module'] + ' exact authenticated source', outcome['source'] == sm[outcome['module']]['pin'])
    ck(outcome['module'] + ' accepted original only', outcome['status'] == 'PASS' and outcome['adoptable_object'])
for leaf in ['MATHEMATICS.md','REPAIR_PINS.json','publication/PUBLISHED.json']:
    src = R / 'root_pending/checkpoint259' / leaf
    dest = P / 'history/root_cp259' / leaf
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src,dest)

api = {'schema':'p196-root-cp259-selection-independent-api-v1',
       'scope':'Six new Root source contracts plus two accepted actual corollaries; direct supplier bodies are retained without replaying their proofs.',
       'own':own,'supplementary':extra,'called':called,'whole_sources':whole,'prints':prints,
       'counts':{'own':len(own),'supplementary':len(extra),'called':len(called),
                 'whole_sources':len(whole),'prints':len(prints)},
       'reused_semantic_supplier':'The phase17 supplier is Semantic-authored and separately authenticated; this peer makes no independent-author claim for it.'}
save('COMPLETE_API.json',api)
save('SOURCE_INDEX.json', {'primary':[dict(module=s['module'],source=s['pin'],path=s['path'],imports=s['imports']) for s in whole if s['role']=='primary'],
                         'supplementary':[dict(module=s['module'],source=s['pin'],path=s['path'],imports=s['imports']) for s in whole if s['role']=='supplementary']})
save('NATIVE_OBSERVATIONS.json', {'scope':'Existing originals only; no compiler, object expansion, or original endpoint request by reviewer.',
                                 'observations':observations,'phase17_authentication':pin((phase17/'AUTHENTICATION.json').read_bytes()),
                                 'unobserved_primary':[PREFIX+n for n in primary if not any(o['module']==PREFIX+n and o['status']=='PASS' for o in observations)]})
argument = {
    'conclusion':'No source, theorem-scope, carry-association, or conditional-selection defect found in the reviewed Root files.',
    'same_witness':'Every actual bridge retains the identical width, rows, caps proof, and allowed base. No equality between rows at different bases is introduced.',
    'nine_to_seventeen':{'width':5,'source_prefix':[5,12,14,14,'p'],'p':[8,9,10],
        'retained_source_widths':[5,5,5,5,4,4,4,4,3],
        'phases':[9,10,11,12,13,14,15,16,17],
        'required_cuts':{'H11(3)':0,'H13(2)':0,'H15(2)':1},
        'selection':'The conditional theorem keeps Selection(Q17[1],H17(2)); the final wrapper obtains it from actual head17=10, actual coefficient<=18, and the accepted full phase17 profile.'},
    'five_to_nine':{'width':6,'source_prefix':[7,10,3,9,12,'m'],'m':[2,6],
        'retained_source_widths':[6,6,6,6,5],'phases':[5,6,7,8,9],
        'required_cuts':{'H5(4)':1,'H6(4)':0,'H7(4)':1,'H9(3)':1},
        'image_branches':['Q9.take4=[5,12,14,13], discharged by its accepted actual exclusion.',
                          'Q9.take5=[5,12,14,14,p] with p=8/9/10, discharged by the conditional phase17 bridge on the same row.']},
    'width_and_suffixes':'Each two_cuts application has the actual row length and the exact deeper inward carry supplied by caps_forward_prefix. The moving steps at8,12,16 each discard one coefficient; all other retained steps preserve the stated prefix width.',
    'final_cover':'Under SAME actual Q5.take6=[7,10,3,9,12,m], width>=6, the intended final theorem leaves exactly the necessary cover m=3 or4 or7..9. No surviving value is claimed to construct a caps witness.',
    'supplementary':'The accepted fifth11 and fifth12/14 small-case attachments preserve their public types across the unavailable-tactic repair; the corrected fifth11 finite contract includes the previously omitted Q9 fifth13 image.',
    'limits':'The review checks exact source/API bindings and proof interfaces. It does not evaluate the finite predicates, replay physical searches, invoke Lean, or assert a new full W20 contradiction.'}
save('ARGUMENT.json',argument)
comparison = {'status':'PASS' if all(c['pass'] for c in checks) else 'FAIL',
              'passed':sum(c['pass'] for c in checks),'failed':sum(not c['pass'] for c in checks),
              'checks':checks,'classification':'Static source/span/interface/original-receipt checks; no mathematical predicate evaluation.'}
save('COMPARISON.json',comparison)
assert comparison['failed']==0, [c for c in checks if not c['pass']]
review = {'schema':'p196-root-cp259-selection-independent-review-v1','status':'CLOSED_NO_SOURCE_AMENDMENT',
          'reviewer':'semantic_review','primary_sources':{n:sm[PREFIX+n]['pin'] for n in primary},
          'supplementary_sources':{n:sm[PREFIX+n]['pin'] for n in supplemental},
          'comparison':pin((P/'COMPARISON.json').read_bytes()),'api':pin((P/'COMPLETE_API.json').read_bytes()),
          'argument':pin((P/'ARGUMENT.json').read_bytes()),'checks':comparison['passed'],
          'defects':[],'native_status':'Only exact retained receipts in NATIVE_OBSERVATIONS are adopted; any remaining source is pending its owner.',
          'native_invocations':0,'finite_predicate_evaluations':0,'physical_query_replays':0,
          'scope_qualification':api['scope'],'reused_author_supplier_qualification':api['reused_semantic_supplier']}
save('REVIEW.json',review)
shutil.copyfile(Path(__file__),P/'CHECKER.py')
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and str(f.relative_to(P)) not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'p196-root-cp259-selection-peer-index-v1','files':files})
handoff=save('HANDOFF.json',{'schema':'p196-root-cp259-selection-peer-handoff-v1','status':'CLOSED_NO_SOURCE_AMENDMENT',
    'review':pin((P/'REVIEW.json').read_bytes()),'index':index,'api':pin((P/'COMPLETE_API.json').read_bytes()),
    'checks':comparison['passed'],'counts':api['counts'],'native_invocations':0,'query_replays':0})
print(json.dumps({'review':pin((P/'REVIEW.json').read_bytes()),'handoff':handoff,'index':index,
                  'api':pin((P/'COMPLETE_API.json').read_bytes()),'counts':api['counts'],
                  'checks':comparison['passed'],'files':len(files)+2},indent=2))
