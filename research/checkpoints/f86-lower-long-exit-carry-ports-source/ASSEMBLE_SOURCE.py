from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
PACKET = ROOT / 'packet'
PARENT = Path('/workspace/scratch/uniform-existing-neutral-run-import-adaptation-0001/packet/proposed_consumer')
ORIGINAL = Path('/workspace/scratch/uniform-lower-first-exit-carry-ports-0001/packet')
PARENT_NAME = 'same_u26_nine_one_fourteen_lower_first_exit_carry_ports'
NAME = 'same_u26_nine_one_fourteen_lower_long_exit_carry_ports'
GENERIC_NAME = 'same_lower_long_exit_carry_ports'
NS = 'P196.Research.LowerLongExitCarryPorts'

def fingerprint(text):
    b = text.encode()
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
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
    return {'start': start, 'colon': colon, 'proof': proof, 'telescope': telescope,
            'conclusion': text[colon + 1:proof].strip(), 'args': args}

def literal(text):
    substitutions = [
        ('Matched A V (j + 1) 8', '(A (j + 1) = 8 + 9 * carry A (V - (j + 1)) ∧ carry A ((j + 1) + 1) = carry A (V - (j + 1)))'),
        ('Matched A V j base', '(A j = base + 9 * carry A (V - j) ∧ carry A (j + 1) = carry A (V - j))'),
        ('Matched A V j 0', '(A j = 0 + 9 * carry A (V - j) ∧ carry A (j + 1) = carry A (V - j))'),
        ('LowerMismatch A V 36', '(A 36 = 9 ∧ carry A (36 + 1) = 1 ∧ carry A (V - 36) = 0)'),
        ('LowerMismatch A V 37', '(A 37 = 9 ∧ carry A (37 + 1) = 1 ∧ carry A (V - 37) = 0)'),
        ('LowerMismatch A V k', '(A k = 9 ∧ carry A (k + 1) = 1 ∧ carry A (V - k) = 0)'),
    ]
    for old, new in substitutions:
        text = text.replace(old, new)
    assert not re.search(r'\b(?:Matched|LowerMismatch|UpperMismatch)\b', text)
    return text

parent = (PARENT / 'LowerFirstExitCarryPorts.lean').read_text()
parent_audit = (PARENT / 'LowerFirstExitCarryPortsAudit.lean').read_text()
original = (ORIGINAL / 'LowerFirstExitCarryPorts.lean').read_text()
construction = json.loads((ORIGINAL / 'SOURCE_CONSTRUCTION.json').read_text())
generic = (ROOT / 'GENERIC_PROOFS.lean.txt').read_text()
public = declaration(parent, PARENT_NAME)
parent_literal = declaration(parent_audit, 'literal_' + PARENT_NAME)
gd = declaration(generic, GENERIC_NAME)
assert len(public['args']) == 51 and public['args'] == parent_literal['args']
assert parent.replace('import ExistingNeutralBandRunSupplier\n',
                      'import P196.PaperBandBudgets.Runs\n', 1) == original

copy_start = parent.index('private theorem row_bit')
copy_end = parent.index('theorem same_lower_neutral_exit_carries')
copies = parent[copy_start:copy_end]
header = parent[:copy_start]
header = header.replace('import LowerNineFiniteMatchedExit\nimport ExistingNeutralBandRunSupplier\n',
                        'import LowerFirstExitCarryPorts\n', 1)
header = header.replace('namespace P196.Research.LowerFirstExitCarryPorts', 'namespace ' + NS, 1)
header += 'open P196.Research.LowerFirstExitCarryPorts\n\n'
at37 = re.sub(r'\bs\b', '37', gd['conclusion'])
old_extension = construction['new_conclusion']
extension = old_extension + ' ∧\n        (41 < j → ' + at37 + ') ∧\n        ((base ≤ 3 ∨ base = 5) → j ≤ 41)'
args = ' '.join(public['args'])
proof = '''  have previous := P196.Research.LowerFirstExitCarryPorts.''' + PARENT_NAME + ' ' + args + '''
  refine ⟨previous,?_⟩
  intro headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  obtain ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,carries,zeroCase⟩ :=
    previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37
  have finite := previous.1
  have interior := finite.1.1.1.2 pTen qEleven uSixteen qTen zeroAt34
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
  have longResult : 41 < j → ''' + at37 + ''' := by
    intro long
    exact same_lower_long_exit_carry_ports U L 37 j base hU hT hR hQ hB
      hcU hcT hcR hcQ hcB hcC hsmall (by omega) (by omega)
      atStart uBase bound runU
  refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,carries,zeroCase,longResult,?_⟩
  intro smallBase
  by_cases short : j ≤ 41
  · exact short
  · obtain ⟨_ul,_tl,_rl,_ula,_uh,_th,_rh,_tRun,_rRun,_qRun,rows⟩ := longResult (by omega)
    rcases rows with four | six | seven | eight
    · have eq := four.1
      omega
    · have eq := six.1
      omega
    · have eq := seven.1
      omega
    · have eq := eight.1
      omega
'''
source = header + copies + generic + '\n\ntheorem ' + NAME + public['telescope'] + ':\n    (' + public['conclusion'] + ') ∧\n    (' + extension + ') := by\n' + proof
source += '\n#print axioms ' + GENERIC_NAME + '\n#print axioms ' + NAME + '\nend ' + NS + '\n'

audit_header = parent_audit[:parent_audit.index('theorem literal_same_lower_neutral_exit_carries')]
audit_header = audit_header.replace('import LowerFirstExitCarryPorts\n', 'import LowerLongExitCarryPorts\n', 1)
audit_header += 'open ' + NS + '\n\n'
audit = audit_header + 'theorem literal_' + GENERIC_NAME + gd['telescope'] + ':\n    ' + gd['conclusion']
audit += ' := by\n  exact ' + GENERIC_NAME + ' ' + ' '.join(gd['args']) + '\n\n'
audit += 'theorem literal_' + NAME + public['telescope'] + ':\n    (' + parent_literal['conclusion'] + ') ∧\n    (' + literal(extension) + ') := by\n'
audit += ('  simpa only [Matched, LowerMismatch, UpperMismatch, FourteenNextValues,\n'
          '    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,\n'
          '    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,\n'
          '    ElevenZeroProfiles] using (' + NAME + ' ' + args + ')\n\n')
audit += '#print axioms literal_' + GENERIC_NAME + '\n#print axioms literal_' + NAME + '\n'
PACKET.mkdir(parents=True, exist_ok=True)
(PACKET / 'LowerLongExitCarryPorts.lean').write_text(source)
(PACKET / 'LowerLongExitCarryPortsAudit.lean').write_text(audit)
metadata = {'schema': 1, 'status': 'SOURCE_ONLY_UNCOMPILED', 'source': fingerprint(source),
    'audit': fingerprint(audit), 'public_telescope': public['telescope'], 'public_arguments': public['args'],
    'generic_telescope': gd['telescope'], 'generic_arguments': gd['args'],
    'parent_source_conclusion': public['conclusion'], 'parent_literal_conclusion': parent_literal['conclusion'],
    'prior_witness_extension': old_extension, 'new_witness_extension': extension,
    'new_literal_witness_extension': literal(extension), 'copied_private_helpers': {
        'names': ['row_bit','row_low','row_high','row_ng','row_grow','existing_nine_band_carry'],
        'whole_source_span': copies, 'binding': fingerprint(copies), 'changed_bytes': 0},
    'new_private_helpers': ['adjacent_actual_eighteen_impossible','long_exit_scalar'],
    'same_selected_j_base_run': True, 'base_zero_branch_retained_verbatim': True,
    'entire_parent_conclusion_retained': True, 'additional_public_premises': [],
    'public_guard_count_unchanged': 8, 'native_executions': 0,
    'parent_status': 'SOURCE_ONLY_UNCOMPILED_IMPORT_ADAPTATION_PROPOSED',
    'parent_source_candidate': '736b1f1146b11e850cb40f11b62a03b7db05dd5d',
    'parent_source_readback': '0f644751fbde34e0a1e2472029e44c9b52a499ee',
    'parent_adaptation_candidate': 'af6ce8dbc8074e0455e6579456b75ba4029dfbc5',
    'parent_adaptation_readback': '67f41d82eca3c8cc84359d85ed5b0e07ba58e03b',
    'new_mathematical_scope': 'For the same first exit, j>41 forces the three preceding T/R/Q runs to be9, actual low U/T/R=100 and reflected U/T/R=011, with the four exact base4/6/7/8 exit families. Bases0/1/2/3/5 are therefore confined to j<=41; the previous stronger base0 result remains unchanged.',
    'no_novel_credit_for_existing_band_theorems': True}
(PACKET / 'SOURCE_CONSTRUCTION.json').write_text(json.dumps(metadata, indent=2) + '\n')
print(json.dumps({'source': metadata['source'], 'audit': metadata['audit'],
                  'actual_arity': len(public['args']), 'generic_arity': len(gd['args'])}))
