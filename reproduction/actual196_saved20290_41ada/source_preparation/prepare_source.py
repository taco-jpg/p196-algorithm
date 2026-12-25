#!/usr/bin/env python3
"""Create only the exact original saved20290 donor transport and binding sources."""
import ast
import hashlib
import json
from pathlib import Path
import re

ROOT = Path('/workspace/scratch/41adaf5a294f/post_v13_defect_delta')
OUT = ROOT / 'saved20290_binding'
NS = 'P196/FoldedDFAMonitor/Native22Refutation'
DECL = 'Agent104.DFASafety.Native22Refutation.'
PINS = {
    'original_intake.json': '7c3236798015ca9f9d7735eb90d209477605223968a2c19e04825e0a6008f5bb',
    'donor_correspondence.json': 'af30c64fdd05c9128fe88f290c9894c49c055da89574e712a2cb3760b6f38a99',
    'ownership_intake.json': '29fac1eec619c98b7edc569f6913175f2bc39933516118cba676df98079476e1'
}

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def put(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open('xb') as handle:
        handle.write(raw)

def write_json(path, obj):
    put(path, (json.dumps(obj, indent=2, sort_keys=True) + '\n').encode())

def positions(text, fragment):
    return [m.start() for m in re.finditer(re.escape(fragment), text)]

def patch(text, before, after, changes, count=None):
    ps = positions(text, before)
    assert ps and (count is None or len(ps) == count), ('Patch occurrence', before, ps)
    after_positions = []
    result = text
    shift = 0
    for p in ps:
        after_positions.append(p + shift)
        shift += len(after) - len(before)
    for p in reversed(ps):
        result = result[:p] + after + result[p + len(before):]
    changes.append({'before': before, 'after': after, 'occurrences': len(ps),
                    'before_offsets': ps, 'after_offsets': after_positions})
    return result

def inverse(text, changes):
    for change in reversed(changes):
        for p in reversed(change['after_offsets']):
            after = change['after']
            assert text[p:p+len(after)] == after
            text = text[:p] + change['before'] + text[p+len(after):]
    return text

def lean_formula(clauses):
    rows = []
    for clause in clauses:
        rows.append('[' + ', '.join('(%d, %s)' % (abs(v)-1, 'true' if v > 0 else 'false')
                                    for v in clause) + ']')
    return '  [' + ',\n   '.join(rows) + ']'

def main():
    assert __debug__
    assert not (OUT/'source_derivation.json').exists(), 'Existing source preparation is preserved'
    for name, pin in PINS.items():
        assert digest((OUT/name).read_bytes()) == pin, name
    intake = json.loads((OUT/'original_intake.json').read_text())
    assert intake['saved_id'] == 20290 and intake['learned_index'] == 827
    assert intake['learned_clause'] == [-5773, -3845] and intake['hint_count'] == 186
    assert intake['projection_row'] == {'saved_action_id':'20290',
                                        'signed_sorted_representative_id':'20290'}
    assert intake['original_records'][1] == '20290 d 18220 0'
    literal_parent = ROOT/'saved20283_20288_binding/lean'/NS/'SavedRup20283Literal.lean'
    original_parent = ROOT/'saved20283_20288_binding/original_sources/SavedRup20283Original.lean'
    old_literal = literal_parent.read_text()
    old_original = original_parent.read_text()
    assert digest(old_literal.encode()) == '01048a23ac372a90fb6c249372ce09a17160abd81b014cec9c9124688feb4bcb'
    assert digest(old_original.encode()) == 'd0489b0d42891e8514e0b295e03a68c68598a1474fe7fe223e2ce9a215fc0f43'
    literal_changes, original_changes = [], []
    literal = patch(old_literal, '20283', '20290', literal_changes)
    literal = patch(literal, 'clauses5759,5760,9577', 'clauses9270,9271,9584', literal_changes, 1)
    old_formula = literal.split('def literalFormula : CNF Nat :=\n',1)[1].split('\n\nprivate def donorRename',1)[0]
    literal = patch(literal, old_formula, lean_formula(intake['local_formula_dimacs']), literal_changes, 1)
    old_tail = literal[literal.index('private def donorRename'):literal.index('\n#print axioms literal_unsat')]
    new_tail = old_tail
    for before, after in [('3837','3844'), ('5020','5027'), ('5384','5977'), ('8058','10092'),
                          ('n8059','n10093'), ('u5385','u5978'), ('n5021','n5028')]:
        new_tail = re.sub(r'\b' + re.escape(before) + r'\b', after, new_tail)
    literal = patch(literal, old_tail, new_tail, literal_changes, 1)
    original = patch(old_original, '20283', '20290', original_changes)
    original = patch(original, 'learned index820', 'learned index827', original_changes, 1)
    original = patch(original, '⟨820, by decide⟩', '⟨827, by decide⟩', original_changes, 1)
    original = patch(original,
        'The accepted donor transport for20290 is reused by fixed variable labels.',
        'The exact literal transport for20290 is used with the original variable labels.',
        original_changes, 1)
    old_hints = re.search(r'savedHintIndices savedIndex = (\[[0-9, ]*\]) := by', original).group(1)
    new_hints = '[' + ', '.join(str(i-1) for i in intake['hint_ids']) + ']'
    original = patch(original, old_hints, new_hints, original_changes, 1)
    assert inverse(literal, literal_changes) == old_literal
    assert inverse(original, original_changes) == old_original
    assert len(literal_changes) == 4 and len(original_changes) == 5
    forbidden = ['sorry', 'admit', 'native_decide', 'ofReduceBool']
    for text in [literal, original]:
        assert not any(re.search(r'\b'+x+r'\b', text) for x in forbidden)
    expected_formula = [[(abs(v)-1, v>0) for v in c] for c in intake['local_formula_dimacs']]
    rendered = literal.split('def literalFormula : CNF Nat :=\n',1)[1].split('\n\nprivate def donorRename',1)[0]
    assert ast.literal_eval(rendered.replace('true','True').replace('false','False')) == expected_formula
    donor_path = ROOT/'saved20282_binding/lean'/NS/'SavedRup20282Literal.lean'
    donor_raw = donor_path.read_bytes()
    assert digest(donor_raw) == '33b6cc2e02d711734f496897712877430096e58838f920405f06ec53e9b4482a'
    put(OUT/'history/accepted20283Literal.lean.txt', old_literal.encode())
    put(OUT/'history/accepted20283Original.lean.txt', old_original.encode())
    put(OUT/'accepted/SavedRup20282Literal.lean.txt', donor_raw)
    receipt_pins = {'official/receipt.json':'69dd66ea9d77dd4c1c5d2242c734e090908799ab2b8e37119412a5c3c0845e9e',
                    'primary_receipt.json':'157bf216f9e6afb3f8e07f627d0bb6bd438323f69a2468ff191ab41f59ba371c'}
    for name, pin in receipt_pins.items():
        source = ROOT/'saved20283_20288_binding/packet/accepted/saved20282_literal'/name
        raw_receipt = source.read_bytes()
        assert digest(raw_receipt) == pin, name
        put(OUT/'accepted'/('SavedRup20282Literal.'+name.replace('/','_')), raw_receipt)
    put(OUT/'lean'/NS/'SavedRup20290Literal.lean', literal.encode())
    put(OUT/'lean'/NS/'SavedRup20290Original.lean', original.encode())
    sources = []
    for name, text, suffixes in [
        ('SavedRup20290Literal', literal, ['literal_unsat']),
        ('SavedRup20290Original', original,
         ['formula_exact','local_unsat','hint_indices_exact','hint_indices_initial','compactCore_entails'])]:
        sources.append({'module': NS.replace('/','.')+'.'+name, 'source':'lean/'+NS+'/'+name+'.lean',
                        'bytes':len(text.encode()),'sha256':digest(text.encode()),'status':'UNCOMPILED',
                        'endpoints':[DECL+name+'.'+s for s in suffixes]})
    derivation = {'schema':'p196-saved20290-exact-source-derivation-v1',
        'saved_id':20290,'learned_index':827,'inputs':PINS,'literal':{
            'before_sha256':digest(old_literal.encode()),'after_sha256':digest(literal.encode()),
            'changes':literal_changes,'inverse_recovery':'EXACT'},'original':{
            'before_sha256':digest(old_original.encode()),'after_sha256':digest(original.encode()),
            'changes':original_changes,'inverse_recovery':'EXACT'},
        'original_core_sha256':intake['input_pins']['rebased_core.cnf'],
        'original_lrat_sha256':intake['input_pins']['rebased_core.lrat'],
        'projection_sha256':intake['input_pins']['saved_shape_representatives.csv'],
        'accepted_donor':'SavedRup20282Literal.literal_unsat',
        'proof_calls':0,'RUP_checks':0,'solver_calls':0,'shape_census_runs':0,'old_proof_replays':0}
    write_json(OUT/'source_derivation.json', derivation)
    manifest = {'schema':'p196-saved20290-two-source-manifest-v1','status':'SOURCE_ONLY_UNCOMPILED',
        'saved_action_ids':[20290],'learned_indices':[827],'modules':2,'endpoints':6,'sources':sources,
        'source_derivation_sha256':digest((OUT/'source_derivation.json').read_bytes()),
        'original_intake_sha256':PINS['original_intake.json'],
        'donor_correspondence_sha256':PINS['donor_correspondence.json'],
        'ownership_intake_sha256':PINS['ownership_intake.json'],
        'accepted_donor_source_sha256':digest(donor_raw),
        'accepted_donor_object_sha256':'82d86ab9bba55e44a92ae58b27b267d2263e76269ba3bcb95805713b0e6cdc4d',
        'accepted_donor_official_receipt_sha256':'69dd66ea9d77dd4c1c5d2242c734e090908799ab2b8e37119412a5c3c0845e9e',
        'full_saved_refutation':'UNPROVED','p196_status':'UNRESOLVED',
        'proof_calls':0,'RUP_checks':0,'solver_calls':0,'shape_census_runs':0}
    write_json(OUT/'source_manifest.json', manifest)
    put(OUT/'README.md', (
        '# Exact original saved action20290\n\n'
        'Two source-only modules / six endpoints bind saved20290/index827.\n'
        'The original186 ordered initial hints, learned[-5773,-3845], separate\n'
        'deletion18220 and compactCore remain exact. Direct accepted20282 reuse\n'
        'maps zero-based3836 to3844 and5019 to5027. The sole missing negative\n'
        'unit follows from original9270/9271/9584; all other185 donor clauses\n'
        'occur literally. No pending20289 theorem is imported.\n\n'
        'Compilation, official same-object replay and six audits remain pending.\n'
        'No new RUP calculation, solver, census, trajectory or accepted replay.\n'
        'Full saved Native22 refutation UNPROVED; P196 UNRESOLVED.\n').encode())
    print(json.dumps(manifest, indent=2, sort_keys=True))

if __name__ == '__main__':
    main()

