from pathlib import Path
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE if (HERE / 'LowerLongExitCarryPorts.lean').is_file() else HERE / 'packet'

def pin(text):
    b = text.encode()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'mode': '100644'}

def header(text, name):
    start = text.index('theorem ' + name + '\n') + len('theorem ' + name)
    depth = 0
    for i in range(start, len(text)):
        if text[i] in '([{': depth += 1
        elif text[i] in ')]}': depth -= 1
        elif text[i] == ':' and depth == 0:
            proof = text.index(' := by', i)
            return text[start:i], text[i + 1:proof].strip()
    raise ValueError('No public header: ' + name)

records = []
def check(name, ok):
    records.append({'name': name, 'pass': bool(ok)})

source = (ROOT / 'LowerLongExitCarryPorts.lean').read_text()
audit = (ROOT / 'LowerLongExitCarryPortsAudit.lean').read_text()
meta = json.loads((ROOT / 'SOURCE_CONSTRUCTION.json').read_text())
scope = json.loads((ROOT / 'SCOPE_AND_PROVENANCE.json').read_text())
bindings = json.loads((ROOT / 'SOURCE_INPUT_BINDINGS.json').read_text())['bindings']
parent = (ROOT / 'reference/PARENT_SOURCE.lean').read_text()
parent_audit = (ROOT / 'reference/PARENT_LITERAL_AUDIT.lean').read_text()
old = json.loads((ROOT / 'reference/PARENT_SOURCE_CONSTRUCTION.json').read_text())
name = 'same_u26_nine_one_fourteen_lower_long_exit_carry_ports'
parent_name = 'same_u26_nine_one_fourteen_lower_first_exit_carry_ports'
generic_name = 'same_lower_long_exit_carry_ports'
tel, conclusion = header(source, name)
ptel, pcon = header(parent, parent_name)
atel, acon = header(audit, 'literal_' + name)
patel, pacon = header(parent_audit, 'literal_' + parent_name)
gtel, gcon = header(source, generic_name)
gat, gac = header(audit, 'literal_' + generic_name)
check('current source fingerprint', pin(source) == meta['source'])
check('current audit fingerprint', pin(audit) == meta['audit'])
check('actual51 source telescope exact parent', tel == ptel == meta['public_telescope'])
check('actual51 literal telescope exact parent', atel == patel == ptel)
check('all51 actual arguments', len(meta['public_arguments']) == 51)
check('generic23 arguments', len(meta['generic_arguments']) == 23)
check('generic whole literal header exact', gtel == gat and gcon == gac)
check('whole parent source conclusion retained', conclusion == '(' + pcon + ') ∧\n    (' + meta['new_witness_extension'] + ')')
check('whole parent literal conclusion retained', acon == '(' + pacon + ') ∧\n    (' + meta['new_literal_witness_extension'] + ')')
check('old complete witness result preserved', meta['prior_witness_extension'] == old['new_conclusion'])
check('new witness extension begins with entire old expression', meta['new_witness_extension'].startswith(old['new_conclusion'] + ' ∧\n'))
check('eight caller-returned guards unchanged', meta['public_guard_count_unchanged'] == 8)
check('no added public premise', meta['additional_public_premises'] == [])
check('same selected witness extraction', 'previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37' in source)
check('existing zero case retained as same variable', 'runU,carries,zeroCase⟩ :=' in source and 'runU,carries,zeroCase,longResult,?_⟩' in source)
check('actual parent derivation used for start port', 'have finite := previous.1' in source and 'finite.1.1.1.2 pTen qEleven uSixteen qTen zeroAt34' in source)
check('complete actual51 parent application', parent_name + ' ' + ' '.join(meta['public_arguments']) in source)
check('complete actual51 literal application', name + ' ' + ' '.join(meta['public_arguments']) in audit)
check('generic literal application complete', generic_name + ' ' + ' '.join(meta['generic_arguments']) in audit)
check('source imports only immediate supplier', re.findall(r'^import (.+)$', source, re.M) == ['LowerFirstExitCarryPorts'])
check('literal audit imports only current module', re.findall(r'^import (.+)$', audit, re.M) == ['LowerLongExitCarryPorts'])
copy = meta['copied_private_helpers']['whole_source_span']
check('six private helper span exact parent', parent[parent.index('private theorem row_bit'):parent.index('theorem same_lower_neutral_exit_carries')] == copy)
check('six private helper span exact current', source[source.index('private theorem row_bit'):source.index('private theorem adjacent_actual_eighteen_impossible')] == copy)
check('six copies preserve entire bytes', meta['copied_private_helpers']['changed_bytes'] == 0 and pin(copy) == meta['copied_private_helpers']['binding'])
check('same future Q/B/C actual equations', 'adjacent_actual_eighteen_impossible (Q U L) L (s + 2)' in source and 'adjacent_actual_eighteen_impossible (Q U L) L (s + 1)' in source)
check('existing Compatible exact supplier', 'two_nongrowth_profile_adjacent' in source and 'compatible.2.2.2.1' in source)
check('existing band theorem reused', source.count('PaperBandBudgets.nine_run_no_overflow') == 4)
check('existing reflected band theorem reused', 'PaperBandBudgets.band_mirror' in source)
check('long exit conditional remains returned guard', '(41 < j → ' in meta['new_witness_extension'])
check('small-base location remains conditional', '((base ≤ 3 ∨ base = 5) → j ≤ 41)' in meta['new_witness_extension'])
check('all four long families explicit', all(('base = ' + str(b)) in gcon for b in [4, 6, 7, 8]))
check('actual base4 low reflected pattern exact', 'base = 4 ∧ carry U (L - (j + 1)) = 0' in gcon)
check('actual base6 low reflected pattern exact', 'base = 6 ∧ carry U (L - (j + 1)) = 1' in gcon)
check('base7 exact Q formula', 'Q U L j = 4 * carry U (L - (j + 1)) +' in gcon)
check('base8 exact Q formula', 'Q U L j = 8 + 4 * carry U (L - (j + 1)) +' in gcon)
check('no unresolved matched alias in full literal', not re.search(r'\b(?:Matched|LowerMismatch|UpperMismatch)\b', acon))
check('all source axiom queries retained', re.findall(r'^#print axioms (.+)$', source, re.M) == [generic_name, name])
check('all literal axiom queries complete', re.findall(r'^#print axioms (.+)$', audit, re.M) == ['literal_' + generic_name, 'literal_' + name])
check('no sorry or axiom admission', not re.search(r'\b(?:sorry|admit|axiom)\b', source + audit))
check('no private identifier guessed', '_private.' not in source + audit)
check('source status uncompiled', scope['status'] == 'SOURCE_ONLY_UNCOMPILED')
check('no native or screening', scope['native_executions'] == scope['computational_screening_runs'] == 0)
check('no object or native authority', scope['new_object'] is None and scope['new_native_authority'] is None)
check('no resource reset', scope['new_resource_allowance'] is False)
check('prior cumulative cost retained', scope['original153_separate_closed_ledger']['consumed_seconds'] == '1177.128410577997596')
check('prior residual cost retained', scope['original153_separate_closed_ledger']['residual_seconds'] == '22.871589422002404')
check('old timeout cause not inferred', scope['original153_separate_closed_ledger']['audit_timeout_cause'] == 'UNESTABLISHED')
check('parent pending status explicit', meta['parent_status'] == 'SOURCE_ONLY_UNCOMPILED_IMPORT_ADAPTATION_PROPOSED')
check('P196 remains undecided', scope['P196'] == 'UNDECIDED')
for file, expected in bindings.items():
    actual = pin((ROOT / 'reference' / file).read_text())
    check('exact reference body: ' + file, actual == {k: expected[k] for k in actual})
recipe = json.loads((ROOT / 'DATA_INPUT_RECIPE.json').read_text())
check('all recipe texts are present', all((ROOT / f).is_file() for f in recipe['ordered_texts']))
report = {'schema': 1, 'status': 'PASS_SOURCE_DATA' if all(r['pass'] for r in records) else 'FAIL_SOURCE_DATA',
    'checks': len(records), 'failed': sum(not r['pass'] for r in records), 'records': records,
    'proof_or_native_execution': False, 'historical_suites_rerun': False,
    'qualification': 'Static source/interface joins only; no Lean acceptance or computational screening.'}
(ROOT / 'SOURCE_DATA.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({k: report[k] for k in ['status','checks','failed']}))
if report['failed']:
    print(json.dumps([r for r in records if not r['pass']]))
    raise SystemExit(1)
