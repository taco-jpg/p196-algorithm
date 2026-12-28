from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PACKET = ROOT / 'packet' if (ROOT / 'packet').is_dir() else ROOT

def fp(text):
    data = text.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(), 'mode': '100644'}

def declaration(text, name):
    start = text.index('theorem ' + name + '\n') + len('theorem ' + name)
    depth = 0
    for colon in range(start, len(text)):
        char = text[colon]
        if char in '([{': depth += 1
        elif char in ')]}': depth -= 1
        elif char == ':' and depth == 0: break
    stop = text.index(' := by', colon)
    telescope = text[start:colon]
    args = []
    depth = 0
    group = None
    for at, char in enumerate(telescope):
        if char == '(':
            if depth == 0: group = at + 1
            depth += 1
        elif char == ')': depth -= 1
        elif char == ':' and depth == 1 and group is not None:
            args.extend(telescope[group:at].strip().split())
            group = None
    return telescope, text[colon + 1:stop].strip(), args

def unwrap(text):
    text = text.strip()
    while text.startswith('(') and text.endswith(')'):
        depth = 0
        for at, char in enumerate(text):
            if char == '(': depth += 1
            elif char == ')': depth -= 1
            if depth == 0: break
        if at != len(text) - 1: break
        text = text[1:-1].strip()
    return text

def split_conjunction(text):
    text = unwrap(text)
    depth = 0
    for at, char in enumerate(text):
        if char == '(': depth += 1
        elif char == ')': depth -= 1
        elif char == '∧' and depth == 0:
            return unwrap(text[:at]), unwrap(text[at + 1:])
    raise ValueError('No top-level conjunction')

def project(text, path):
    for choice in path: text = split_conjunction(text)[choice - 1]
    return text

def expand_new(text):
    replacements = [
        ('Matched A V (j + 1) 8', '(A (j + 1) = 8 + 9 * carry A (V - (j + 1)) ∧ carry A ((j + 1) + 1) = carry A (V - (j + 1)))'),
        ('Matched A V j base', '(A j = base + 9 * carry A (V - j) ∧ carry A (j + 1) = carry A (V - j))'),
        ('Matched A V j 0', '(A j = 0 + 9 * carry A (V - j) ∧ carry A (j + 1) = carry A (V - j))'),
        ('LowerMismatch A V 36', '(A 36 = 9 ∧ carry A (36 + 1) = 1 ∧ carry A (V - 36) = 0)'),
        ('LowerMismatch A V 37', '(A 37 = 9 ∧ carry A (37 + 1) = 1 ∧ carry A (V - 37) = 0)'),
        ('LowerMismatch A V k', '(A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0)'),
    ]
    for before, after in replacements: text = text.replace(before, after)
    return text

records = []
def check(name, value, evidence=None):
    records.append({'name': name, 'pass': bool(value), 'evidence': evidence})

source = (PACKET / 'LowerFirstExitCarryPorts.lean').read_text()
audit = (PACKET / 'LowerFirstExitCarryPortsAudit.lean').read_text()
parent = (PACKET / 'reference/PARENT_SOURCE.lean').read_text()
parent_audit = (PACKET / 'reference/PARENT_LITERAL_AUDIT.lean').read_text()
construction = json.loads((PACKET / 'SOURCE_CONSTRUCTION.json').read_text())
closure = json.loads((PACKET / 'SOURCE_INPUT_CLOSURE.json').read_text())
scope = json.loads((PACKET / 'SCOPE_AND_PROVENANCE.json').read_text())
parent_report = json.loads((PACKET / 'reference/PARENT_LEAN_VERIFICATION.json').read_text())
name = 'same_u26_nine_one_fourteen_lower_first_exit_carry_ports'
parent_name = 'same_u26_nine_one_fourteen_lower_has_finite_matched_exit'
current = declaration(source, name)
prior = declaration(parent, parent_name)
current_audit = declaration(audit, 'literal_' + name)
prior_audit = declaration(parent_audit, 'literal_' + parent_name)
check('current source fingerprint', fp(source) == construction['source'])
check('current audit fingerprint', fp(audit) == construction['audit'])
check('exact source telescope retained', current[0] == prior[0])
check('all 51 arguments retained', current[2] == prior[2] and len(current[2]) == 51)
check('literal audit has exact 51 source arguments', current_audit[2] == current[2])
check('source parent conclusion retained as exact first conjunct', current[1] == '(' + prior[1] + ') ∧\n    (' + construction['new_conclusion'] + ')')
check('expanded parent audit retained as exact first conjunct', current_audit[1] == '(' + prior_audit[1] + ') ∧\n    (' + construction['new_literal_conclusion'] + ')')
check('new conclusion literal expansion is exact', expand_new(construction['new_conclusion']) == construction['new_literal_conclusion'])
check('complete actual parent application', source.count('P196.Research.LowerNineFiniteMatchedExit.' + parent_name + ' ' + ' '.join(prior[2])) == 1)
check('parent result retained directly', 'refine ⟨previous,?_⟩' in source)
check('same first-exit witness obtained from parent', 'previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37' in source)
check('same j/base/run returned', 'refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,carries,?_⟩' in source)
check('no new actual premise', construction['added_public_premises'] == [])
check('base zero remains a conclusion guard', 'base = 0 → 38 < j ∧ j ≤ 41 ∧' in current[1])
check('head guard retained in source extension', construction['new_conclusion'].startswith('Q U L 0 ≠ 8 →'))
check('seven remaining guards retained exactly', 'P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →\n      LowerMismatch A V 36 → LowerMismatch A V 37 →' in construction['new_conclusion'])
check('U37 conclusion obtained through retained interior projection', 'U 37 = 10 ∨ U 37 = 11' in project(prior[1], [1,1,1,2]))
check('U38 nonzero obtained through retained following projection', 'LowerMismatch A V 37 → U 38 ≠ 0' in project(prior[1], [1,1,2]))
check('base0 does not silently become positive', 'have nonempty : 38 < j' in source and 'notZero38 zero38' in source)
generics = [
    ('same_lower_neutral_exit_carries', 14),
    ('same_lower_zero_exit_profile', 15),
    ('same_lower_zero_exit_next_profile', 30),
    ('same_lower_zero_exit_is_nearby', 21),
]
for public, count in generics:
    actual = declaration(source, public)
    literal = declaration(audit, 'literal_' + public)
    check(public + ': exact arity', len(actual[2]) == count)
    check(public + ': literal telescope expansion', literal[0] == expand_new(actual[0]))
    check(public + ': complete literal conclusion', literal[1] == expand_new(actual[1]))
    check(public + ': complete audit application', '(' + public + ' ' + ' '.join(actual[2]) + ')' in audit)
    check(public + ': source query retained', '#print axioms ' + public in source)
    check(public + ': audit query retained', '#print axioms literal_' + public in audit)
check('actual source axiom query', '#print axioms ' + name in source)
check('actual complete literal axiom query', '#print axioms literal_' + name in audit)
check('only checked parent and existing repository supplier imported', re.findall(r'^import (.+)$', source, re.M) == ['LowerNineFiniteMatchedExit', 'P196.PaperBandBudgets.Runs'])
check('no pending Root wrapper imported', 'import LowerNineMatchedExitReturn' not in source and 'import LowerNineMatchedExitHeadResolved' not in source)
check('existing neutral carry theorem used', 'PaperBandBudgets.band_carry' in source)
check('existing neutral output theorem used', 'PaperBandBudgets.nine_run_no_overflow' in source)
check('existing mirror-band theorem used', 'PaperBandBudgets.band_mirror' in source)
check('existing actual future compatibility theorem used', 'two_nongrowth_profile_adjacent (nextColumns (Q U L) L) (L + 1)' in source)
check('exact forbidden future B value18', 'have bEighteen : nextColumns (Q U L) L (s + 3) = 18' in source and 'compatible.2.2.2.1 (by decide)' in source)
check('same actual future B/C hypotheses used', 'hB.2.2.1 hB.2.2.2.1 hcB hcC hsmall (s + 2)' in source)
check('zero-exit high support retained', 'Q U L j = 10 ∨ Q U L j = 11 ∨ Q U L j = 12' in current[1])
check('zero-exit Q9 excluded', 'Q U L j ≠ 9' in current[1])
check('same next ancestor base8 retained', 'P (j + 1) = 8 ∧ Matched A V (j + 1) 8' in current[1])
check('Q10 next16/17 profile retained', 'Q U L (j + 1) = 16 ∨ Q U L (j + 1) = 17' in current[1])
check('Q11 next18 profile retained', 'Q U L j = 11 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 18' in current[1])
check('Q12 next9 profile retained', 'Q U L j = 12 → R U L (j + 1) = 9 ∧ Q U L (j + 1) = 9' in current[1])
for key, text in [('source', source), ('audit', audit)]:
    check(key + ': no proof holes', not re.search(r'\b(?:sorry|admit|axiom|unsafe|run_cmd)\b', text))
    check(key + ': no private identifier guessing', '_private.' not in text)
    check(key + ': no trust bypass', 'set_option debug' not in text and 'native_decide' not in text)
check('checked parent source exact', fp(parent) == parent_report['sources']['source']['binding'])
check('checked parent literal audit exact', fp(parent_audit) == parent_report['sources']['audit']['binding'])
check('parent stages already passed, not repeated', parent_report['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and scope['accepted_parent_stage_reruns'] == 0)
check('parent object bound exactly', closure['parent_object'] == parent_report['generated_objects']['LowerNineFiniteMatchedExit'])
check('repository source graph size', len(closure['repository_sources']) == 17)
check('unadmitted-to-this-map source obligations explicit', len(closure['required_modules_not_in_this_parent_input_map']) == 16)
for module, row in closure['repository_sources'].items():
    body = (PACKET / row['saved_file']).read_text()
    check(module + ': exact complete source binding', fp(body) == row['binding'])
    imports = [token for line in body.splitlines() if line.startswith('import ') for token in line.split()[1:]]
    check(module + ': exact imports', imports == row['imports'])
    check(module + ': every project dependency present', all(not dep.startswith('P196.') or dep in closure['repository_sources'] for dep in imports))
check('source-only state retained', scope['status'] == 'SOURCE_ONLY_UNCOMPILED' and construction['status'] == scope['status'])
check('no native authority or operation', scope['native_executions'] == 0 and scope['original_acquisitions'] == 0 and scope['controller_executions'] == 0)
check('no budget reset', scope['original153_separate_ledger']['consumed_seconds'] == '1177.128410577997596' and scope['original153_separate_ledger']['residual_seconds'] == '22.871589422002404')
check('P196 still undecided', scope['P196'] == 'UNDECIDED' and not scope['canonical_pool_admission'])
result = {'schema': 1, 'status': 'PASS_SOURCE_DATA_ONLY' if all(r['pass'] for r in records) else 'FAILED_SOURCE_DATA',
          'checks': len(records), 'failed': sum(not r['pass'] for r in records), 'records': records,
          'proof_execution': False, 'finite_screening': False, 'native_executions': 0,
          'qualification': 'These are source/identity checks, not Lean elaboration or independent mathematical approval.'}
(PACKET / 'SOURCE_DATA.json').write_text(json.dumps(result, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({key: result[key] for key in ['status','checks','failed']}))
if result['failed']:
    print(json.dumps([r for r in records if not r['pass']], indent=2))
    raise SystemExit(1)
