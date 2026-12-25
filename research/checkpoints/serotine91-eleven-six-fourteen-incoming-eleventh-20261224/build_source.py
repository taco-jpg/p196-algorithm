from pathlib import Path
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
PARENT = BASE.parent / 'incoming_tenth'
PARENT_OWNER = 'LOCAL_INCOMING_TENTH_PENDING_REVIEW_AND_IMMUTABLE_ARCHIVE'
PARENT_MODULE = 'P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth'
SHORT = 'ElevenSixFourteenIncomingEleventh'
MODULE = 'P196.Direct196Nongrowth.' + SHORT
source = (PARENT / 'ElevenSixFourteenIncomingTenth.lean.txt').read_text()


def signature(text, name):
    start = text.index('theorem ' + name) + len('theorem ' + name)
    end = text.index(' := by', start)
    header = text[start:end]
    depth, groups, group_start, colon = 0, [], None, None
    for i, char in enumerate(header):
        if char == '(':
            if depth == 0:
                group_start = i
            depth += 1
        elif char == ')':
            depth -= 1
            if depth == 0:
                groups.append(header[group_start + 1:i])
        elif char == ':' and depth == 0:
            colon = i
            break
    assert colon is not None
    args = []
    for group in groups:
        m = re.match(r'\s*([A-Za-z0-9_ ]+)\s*:', group)
        assert m, group
        args.extend(m.group(1).split())
    return header[:colon].rstrip(), header[colon + 1:].strip(), args


def declaration(text, name):
    pattern = (r'(?:private )?theorem ' + re.escape(name) +
               r'\b[\s\S]*?(?=\n\n(?:private theorem|theorem|#print))')
    m = re.search(pattern, text)
    assert m, name
    return m.group(0)


def outer_tail(text):
    assert text.startswith('(')
    depth = 0
    for i, char in enumerate(text):
        if char == '(':
            depth += 1
        elif char == ')':
            depth -= 1
            if depth == 0:
                assert text[i + 1:].lstrip().startswith('∧')
                return text[i + 1:].lstrip()[1:].strip()
    raise AssertionError('outer pair missing')


pb, pp, pa = signature(source, 'physical_three_growths_tenth')
ab, ap, aa = signature(source, 'actual196_same_predecessors_tenth')
wb, _, wa = signature(source, 'actual196_tenth_restriction')
parent_tail = outer_tail(pp)


def branches(f='f', a='a'):
    return f'''(({a} 9 = 14 ∧
      (({f} 9 = 8 ∧ carry {f} 10 = 0 ∧ carry {f} (F-9) = 0) ∨
       ({f} 9 = 17 ∧ carry {f} 10 = 1 ∧ carry {f} (F-9) = 1)) ∧
      carry {a} 10 = 1 ∧ carry {a} (A-9) = 1) ∨
     ({a} 9 = 5 ∧ {f} 8 = 15 ∧ {f} 9 = 9 ∧
      carry {f} 9 = 1 ∧ carry {f} 10 = 1 ∧
      carry {f} (F-9) = 0 ∧ carry {f} (F-10) = 0 ∧
      carry {a} 10 = 0 ∧ carry {a} (A-9) = 0))'''


def continuation(f='f', a='a', e='e', u='u'):
    return f'''10 < F ∧ {e} 9 = 9 ∧
    carry {e} 10 = 0 ∧ carry {e} (E-10) = 1 ∧
    {branches(f,a)} ∧
    9 ≤ {e} 10 ∧ {e} 10 ≤ 15 ∧
    {u} 10 = {e} 10 % 10 ∧ ({u} 10 ≤ 5 ∨ {u} 10 = 9)'''


tail = continuation()
actual_tail = continuation('(columnSum f F)', '(columnSum a A)',
                           '(columnSum e E)', '(columnSum d L)')

prefix = '''import P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth

/-!
Conditional incoming-only continuation through the eleventh current coefficient.
With the SAME current coordinates six through nine all nine, the predecessor
coefficient a9 splits into fourteen or five. The five branch is retained with
its exact f8/f9 and low/reflected carry correlations. The complete IncomingTenth
conclusion is retained. Interior room is F>=11, proved from reflection; this
source does not claim F>=12. The next current coefficient is at most five or
is nine, leaving the value five possible in the stated conclusion.
No future clock, palindrome, additional actual age, or periodic invariant is used.
Source-only until the parent and this module pass their original native gates.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''

private_proof = (BASE/'private_proof.lean.txt').read_text().replace('@@PARENT@@', parent_tail).replace('@@TAIL@@', tail).replace('@@BRANCH@@', branches()) + '\n'

physical_header = ('theorem physical_three_growths_eleventh' + pb +
    '\n    (hu9 : u 9 = 9) :\n    (' + pp + ') ∧\n    ' + tail)
physical_body = ''' := by
  have hprevious := ElevenSixFourteenIncomingTenth.physical_three_growths_tenth
    f a e u F A E hf ha he hF hAF hEA hfg hag heg hfa hae heu
    hf4 hfdiff ha4 he4 hu5 hf0 hu6 hu7 hu8
  refine ⟨hprevious,?_⟩
  exact eleventh_from_tenth f a e u F A E hf ha he hAF hEA hfg hag heg
    hfa hae heu hf0 hu9 hprevious.2

'''

actual_header = ('theorem actual196_same_predecessors_eleventh' + ab +
    '\n    (hu9 : columnSum d L 9 = 9) :\n    (' + ap + ') ∧\n    ' + actual_tail)
parent_actual = declaration(source, 'actual196_same_predecessors_tenth')
canonical_transport = parent_actual[
    parent_actual.index('  have hcurrent5 :='):
    parent_actual.index('  have hphysical :=')]
actual_body = ''' := by
  have hprevious := ElevenSixFourteenIncomingTenth.actual196_same_predecessors_tenth
    t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7 hu8
''' + canonical_transport + '''  have hphysical := eleventh_from_tenth
    (columnSum f F) (columnSum a A) (columnSum e E) (columnSum d L) F A E
    hfadm haadm headm hAF hEA hfg hag heg
    (fun i hi => (hfa i hi).symm)
    (fun i hi => (hae i hi).symm)
    (fun i hi => (hed i (by omega)).symm)
    hf0 hu9 hprevious.2
  exact ⟨hprevious,hphysical⟩

'''

wrapper_header = ('theorem actual196_eleventh_restriction' + wb +
    '\n    (hu9 : columnSum d L 9 = 9) :\n' +
    '    14 ≤ L ∧ (columnSum d L 10 ≤ 5 ∨ columnSum d L 10 = 9)')
wrapper_body = ''' := by
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit 196 (t-3))
    (orbit_positive 196 (by decide) (t-3))
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit 196 (t-2))
    (orbit_positive 196 (by decide) (t-2))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))
    (orbit_positive 196 (by decide) (t-1))
  obtain ⟨hprevious,hF11,_he9,_heLow10,_heBack10,_hbranches,
    _he10lo,_he10hi,_hrem,hcases⟩ :=
    actual196_same_predecessors_eleventh t f a e d F A E L hf ha he hd hL hcurrent hu6 hu7 hu8 hu9
  have hLF : L = F+3 := hprevious.1.1.1.1
  exact ⟨by omega,hcases⟩

'''

names = ['physical_three_growths_eleventh', 'actual196_same_predecessors_eleventh',
         'actual196_eleventh_restriction']
headers = [physical_header, actual_header, wrapper_header]
arguments = [pa + ['hu9'], aa + ['hu9'], wa + ['hu9']]
helpers = '\n\n'.join(declaration(source, name) for name in
                      ['next_agrees', 'back_equation', 'growth_identity'])
full = (prefix + helpers + '\n\n' + private_proof + physical_header + physical_body +
        actual_header + actual_body + wrapper_header + wrapper_body +
        '\n'.join('#print axioms ' + name for name in names) +
        '\nend ' + MODULE + '\n')
(BASE / (SHORT + '.lean.txt')).write_text(full)

audit_header = ('import ' + MODULE + '\n' +
    'open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n' +
    'open DecimalPrefixObstruction SevenColumnProjection\n' +
    'set_option autoImplicit false\nset_option Elab.async false\n' +
    'set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n')
examples = []
for name, header, args in zip(names, headers, arguments):
    examples.append(header.replace('theorem ' + name, 'example', 1) +
                    ' :=\n  ' + MODULE + '.' + name + ' ' + ' '.join(args) + '\n')
audit = audit_header + '\n'.join(examples) + '\n' + '\n'.join(
    '#print axioms ' + MODULE + '.' + name for name in names) + '\n'
(BASE / 'ImportedAudit.lean.txt').write_text(audit)
metadata = {'module': MODULE, 'endpoints': [MODULE + '.' + n for n in names],
            'type_examples': examples, 'audit_header': audit_header, 'audit_layout': 'batched'}
(BASE / 'ENDPOINTS.json').write_text(json.dumps(metadata, indent=2, ensure_ascii=False) + '\n')


def pin(path):
    data = path.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest()}


provenance = {
    'schema': 'p196-r91-incoming-eleventh-source-v1',
    'status': 'SOURCE_ONLY_UNCOMPILED_PENDING_PARENT_AND_INDEPENDENT_REVIEW',
    'module': MODULE,
    'parent_owner': PARENT_OWNER,
    'parent_directory': 'research/checkpoints/serotine91-eleven-six-fourteen-incoming-tenth-20261224',
    'parent_module': PARENT_MODULE,
    'parent_source': pin(PARENT / 'ElevenSixFourteenIncomingTenth.lean.txt'),
    'parent_audit': pin(PARENT / 'ImportedAudit.lean.txt'),
    'parent_metadata': pin(PARENT / 'ENDPOINTS.json'),
    'source': pin(BASE / (SHORT + '.lean.txt')),
    'audit': pin(BASE / 'ImportedAudit.lean.txt'),
    'metadata': pin(BASE / 'ENDPOINTS.json'),
    'public_endpoints': names,
    'complete_parent_preserved': ['physical_three_growths_tenth', 'actual196_same_predecessors_tenth'],
    'new_public_premise': 'The SAME current columnSum d L 9 equals nine; prior SAME U6=U7=U8=9 premises are retained.',
    'new_conclusion': 'Exact e9=9 and actual carry branch A (a9=14,f9=8/17) or B (a9=5,f8=15,f9=9); F>=11, e10 in [9,15], U10=e10%10 and U10<=5 or U10=9. U10=5 is not excluded.',
    'room': 'F=10 would reflect f9 to f0=18, contradicting f9 in {8,17,9}. Thus F>=11 and L>=14. No F>=12 claim is made.',
    'same_rows': ['f at t-3', 'a at t-2', 'e at t-1', 'd at t'],
    'copied_private_helpers': ['next_agrees', 'back_equation', 'growth_identity'],
    'canonical_transport': 'Copied unchanged from the exact parent actual proof; accepted ThirdGrowth supplies widths, carries and f0=18. Qualified numeric196_width_bounds derives the time subtraction room internally.',
    'scope': 'Incoming algebra only; no future-clock, palindrome, new public age premise, trajectory evaluation, inverse query, census, or induction claim.',
    'new_native_executions': 0,
    'old_native_executions': 0,
    'remote_calls_during_source_authoring': 0,
    'branch_mutations': 0,
    'activation_owner': 'root'
}
(BASE / 'PROVENANCE.json').write_text(json.dumps(provenance, indent=2, ensure_ascii=False) + '\n')
print(json.dumps({'source':provenance['source'], 'audit':provenance['audit'],
                  'metadata':provenance['metadata'], 'new_native_executions':0}, indent=2))
