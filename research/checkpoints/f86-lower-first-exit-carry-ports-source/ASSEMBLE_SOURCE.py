from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PACKET = ROOT / 'packet'
PARENT_DIR = Path('/workspace/scratch/root468-lower-nine-finite-exit166-correction01/native/source')
PARENT_NAME = 'same_u26_nine_one_fourteen_lower_has_finite_matched_exit'
NAME = 'same_u26_nine_one_fourteen_lower_first_exit_carry_ports'
NS = 'P196.Research.LowerFirstExitCarryPorts'

def fingerprint(text):
    data = text.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(),
            'mode': '100644'}

def declaration(text, name):
    start = text.index('theorem ' + name + '\n')
    begin = start + len('theorem ' + name)
    depth = 0
    colon = None
    for at in range(begin, len(text)):
        char = text[at]
        if char in '([{': depth += 1
        elif char in ')]}': depth -= 1
        elif char == ':' and depth == 0:
            colon = at
            break
    assert colon is not None
    proof = text.index(' := by', colon)
    telescope = text[begin:colon]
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
    return {'start': start, 'colon': colon, 'proof': proof,
            'telescope': telescope, 'conclusion': text[colon + 1:proof].strip(), 'args': args}

def literal(text):
    replacements = [
        ('Matched A V (j + 1) 8', '(A (j + 1) = 8 + 9 * carry A (V - (j + 1)) ∧ carry A ((j + 1) + 1) = carry A (V - (j + 1)))'),
        ('Matched A V j base', '(A j = base + 9 * carry A (V - j) ∧ carry A (j + 1) = carry A (V - j))'),
        ('Matched A V j 0', '(A j = 0 + 9 * carry A (V - j) ∧ carry A (j + 1) = carry A (V - j))'),
        ('LowerMismatch A V 36', '(A 36 = 9 ∧ carry A (36 + 1) = 1 ∧ carry A (V - 36) = 0)'),
        ('LowerMismatch A V 37', '(A 37 = 9 ∧ carry A (37 + 1) = 1 ∧ carry A (V - 37) = 0)'),
        ('LowerMismatch A V k', '(A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0)'),
    ]
    for old, new in replacements:
        text = text.replace(old, new)
    assert not re.search(r'\b(?:Matched|LowerMismatch|UpperMismatch)\b', text)
    return text

parent = (PARENT_DIR / 'LowerNineFiniteMatchedExit.lean').read_text()
parent_audit = (PARENT_DIR / 'LowerNineFiniteMatchedExitAudit.lean').read_text()
generic = (ROOT / 'GENERIC_PROOFS.lean.txt').read_text()
public = declaration(parent, PARENT_NAME)
literal_parent = declaration(parent_audit, 'literal_' + PARENT_NAME)
assert len(public['args']) == 51 and public['args'] == literal_parent['args']
generics = [
    'same_lower_neutral_exit_carries',
    'same_lower_zero_exit_profile',
    'same_lower_zero_exit_next_profile',
    'same_lower_zero_exit_is_nearby',
]
generic_declarations = {name: declaration(generic, name) for name in generics}
at37 = lambda text: re.sub(r'\bs\b', '37', text)
carry_type = at37(generic_declarations[generics[0]]['conclusion'])
zero_type = at37(generic_declarations[generics[1]]['conclusion'])
next_type = at37(generic_declarations[generics[2]]['conclusion'])
extension = '''Q U L 0 ≠ 8 →
      P 30 = 10 → Q U L 30 = 11 → U 32 = 16 → Q U L 32 = 10 → U 34 = 0 →
      LowerMismatch A V 36 → LowerMismatch A V 37 →
      ∃ j base, 37 < j ∧ j + 1 < V ∧ base ≤ 8 ∧
        Matched A V j base ∧ P j = base + 10 ∧ U j = base ∧
        carry P (W - j) = 1 ∧ carry P (j + 1) = 1 ∧ j + 3 < L ∧
        (∀ k, 37 ≤ k → k < j → LowerMismatch A V k ∧ P k = 9 ∧
          carry P (k + 1) = 0 ∧ carry P (W - k) = 1) ∧
        (∀ k, 37 < k → k < j → U k = 9) ∧
        (''' + carry_type + ''') ∧
        (base = 0 → 38 < j ∧ j ≤ 41 ∧
          (''' + zero_type + ''') ∧
          (''' + next_type + '))'
args = ' '.join(public['args'])
proof = '''  have previous := P196.Research.LowerNineFiniteMatchedExit.''' + PARENT_NAME + ' ' + args + '''
  refine ⟨previous,?_⟩
  intro headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  obtain ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU⟩ :=
    previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  have interior := previous.1.1.1.2 pTen qEleven uSixteen qTen zeroAt34
  have branch := interior.2.2 lower36
  have atStart : U 37 = 10 ∨ U 37 = 11 := by
    rcases branch with matched | continuing
    · obtain ⟨oldBase,_positive,_bound,matched,rest⟩ := matched
      have lowMatch := matched.2
      have lowMismatch := lower37.2.1
      have backMismatch := lower37.2.2
      simp only [Nat.reduceAdd] at lowMatch lowMismatch
      omega
    · exact continuing.2.2.1
  have notZero38 : U 38 ≠ 0 :=
    ((previous.1.1.2 pTen qEleven uSixteen qTen zeroAt34 lower36).2 lower37).1
  clear previous
  have carries := same_lower_neutral_exit_carries U L 37 j base hU hT hcU
    after (by omega) atStart uBase bound runU
  refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,carries,?_⟩
  intro baseZero
  have uZero : U j = 0 := by simpa only [baseZero] using uBase
  have nonempty : 38 < j := by
    by_cases same : j = 38
    · have zero38 : U 38 = 0 := by simpa only [same] using uZero
      exact False.elim (notZero38 zero38)
    · omega
  have zeroProfile := same_lower_zero_exit_profile U L 37 j hU hT hR hcU hcT hcR
    (by omega) (by omega) atStart uZero runU
  have zeroMatch : Matched A V j 0 := by simpa only [baseZero] using matchAt
  have pTenAt : P j = 10 := by simpa only [baseZero,Nat.zero_add] using pBase
  have nextProfile := same_lower_zero_exit_next_profile A P U V W L 37 j
    hA hP hU hT hR hWV hLW inner hGrowA hGrowP hAP hPU hcU hcT hcR
    zeroMatch pTenAt lowAfter (by omega) atStart uZero runU
  have nearby := same_lower_zero_exit_is_nearby U L 37 j hU hT hR hQ hB
    hcU hcT hcR hcQ hcB hcC hsmall (by omega) (by omega) atStart uZero runU
  exact ⟨nonempty,by omega,zeroProfile,nextProfile⟩
'''
header = parent[:parent.index('private theorem row_bit')]
header = header.replace('import LowerNineReflectedZeroExclusion\n',
                        'import LowerNineFiniteMatchedExit\nimport P196.PaperBandBudgets.Runs\n', 1)
header = header.replace('namespace P196.Research.LowerNineFiniteMatchedExit', 'namespace ' + NS, 1)
header += 'open P196.Research.LowerNineFiniteMatchedExit\n\n'
source = header + generic + '\n\ntheorem ' + NAME + public['telescope'] + ':\n    (' + public['conclusion'] + ') ∧\n    (' + extension + ') := by\n' + proof
source += '\n' + '\n'.join('#print axioms ' + name for name in generics + [NAME]) + '\nend ' + NS + '\n'

audit_header = parent_audit[:parent_audit.index('theorem literal_one_zero_head_forces_eight')]
audit_header = audit_header.replace('import LowerNineFiniteMatchedExit', 'import LowerFirstExitCarryPorts', 1)
audit_header += 'open ' + NS + '\n\n'
audit_parts = [audit_header]
for name in generics:
    data = generic_declarations[name]
    audit_parts.append('theorem literal_' + name + literal(data['telescope']) + ':\n    ' + literal(data['conclusion']) +
                       ' := by\n  simpa only [Matched] using (' + name + ' ' + ' '.join(data['args']) + ')\n\n')
audit_parts.append('theorem literal_' + NAME + public['telescope'] + ':\n    (' + literal_parent['conclusion'] + ') ∧\n    (' + literal(extension) + ') := by\n')
audit_parts.append('  simpa only [Matched, LowerMismatch, UpperMismatch, FourteenNextValues,\n'
                   '    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,\n'
                   '    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,\n'
                   '    ElevenZeroProfiles] using (' + NAME + ' ' + args + ')\n\n')
audit_parts.append('\n'.join('#print axioms literal_' + name for name in generics + [NAME]) + '\n')
audit = ''.join(audit_parts)

PACKET.mkdir(parents=True, exist_ok=True)
(PACKET / 'LowerFirstExitCarryPorts.lean').write_text(source)
(PACKET / 'LowerFirstExitCarryPortsAudit.lean').write_text(audit)
construction = {
    'schema': 1, 'status': 'SOURCE_ONLY_UNCOMPILED',
    'source': fingerprint(source), 'audit': fingerprint(audit),
    'actual_telescope': public['telescope'], 'actual_arguments': public['args'],
    'parent_source_conclusion': public['conclusion'],
    'parent_literal_conclusion': literal_parent['conclusion'],
    'new_conclusion': extension, 'new_literal_conclusion': literal(extension),
    'generic_public_headers': {name: data['telescope'] + ':\n' + data['conclusion'] for name, data in generic_declarations.items()},
    'same_first_exit_witness': True, 'base_zero_preserved': True,
    'added_public_premises': [], 'native_executions': 0,
    'supplier_admission_required': ['P196.PaperBandBudgets.Runs and its exact dependency cone'],
    'parent': {'checked_commit': '1b4a9f5dfd38c9c511437d38ab71d23c0db62dad',
               'checked_readback': '0e1e838a79cdeb43728a76c8aba3b6560b7df9d1',
               'source': fingerprint(parent), 'audit': fingerprint(parent_audit)},
    'claim_scope': 'Existing Root468 lower-carry-ports source assignment; no live lease inferred or independently queried.',
    'scope_qualification': 'This imports only the checked finite-exit component, not the uncompiled Root matched-return/head-discharge successors. Existing neutral-run theorems are reused, not re-proved as new mathematical results.'
}
(PACKET / 'SOURCE_CONSTRUCTION.json').write_text(json.dumps(construction, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({'source': construction['source'], 'audit': construction['audit'],
                  'actual_arguments': len(public['args']), 'generic_arguments': {name: len(data['args']) for name, data in generic_declarations.items()}}))
