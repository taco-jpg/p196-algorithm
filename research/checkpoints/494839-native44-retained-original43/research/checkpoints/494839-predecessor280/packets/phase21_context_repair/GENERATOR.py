from pathlib import Path
import hashlib
import json

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/phase21_thirteen_low_reduced/context_repair'
old_path = R / 'semantic_pending/phase21_thirteen_low_reduced/source/P196/W20ScalarT240/Terminal21ThirteenLowFourthReduced.lean'
old = old_path.read_text()
def pin(text):
    raw = text.encode()
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}
assert pin(old)['git_blob'] == '86d9e1d296e8ba1765271659c0c31e53d58fe3bf'

helpers = '''private theorem eleven_incompatible (r : Nat) (hr : r=11)
    (cover : r=10 ∨ r=14) : False := by omega

private theorem above_fourteen_incompatible (r c : Nat) (hr : r=15+c)
    (cover : r=10 ∨ r=14) : False := by omega

private theorem small_increment_zero (r c : Nat) (hc : c≤1)
    (hr : r=10+c) (cover : r=10 ∨ r=14) : c=0 := by omega

'''
marker = 'theorem profile_reduce (v a b c d : Nat)'
assert old.count(marker) == 1
new = old.replace(marker, helpers + marker, 1)
replacements = [
    ('    have r := third_value q25 11 q25eq\n    omega\n',
     '    have r := third_value q25 11 q25eq\n    exact False.elim (eleven_incompatible (q25.getD 2 0) r cover)\n'),
    ('    have r := third_value q25 (15+c) q25eq\n    omega\n',
     '    have r := third_value q25 (15+c) q25eq\n    exact False.elim (above_fourteen_incompatible (q25.getD 2 0) c r cover)\n'),
    ('    have c0 : c=0 := by omega\n',
     '    have c0 : c=0 := small_increment_zero (q25.getD 2 0) c cb r cover\n'),
    ('''  · rcases h.1 with h | h <;> omega
  · rcases h.1 with h | h <;> omega
  · rcases h.1 with h | h | h <;> omega
''', '''  · rcases h.1 with h | h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩)))
  · rcases h.1 with h | h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩))))
  · rcases h.1 with h | h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,h.2.1⟩)))))
''')
]
for before, after in replacements:
    assert new.count(before) == 1
    new = new.replace(before, after, 1)

inverse = new
for before, after in reversed(replacements):
    assert inverse.count(after) == 1
    inverse = inverse.replace(after, before, 1)
assert inverse.count(helpers) == 1
inverse = inverse.replace(helpers, '', 1)
assert inverse == old

target = D / 'source/P196/W20ScalarT240/Terminal21ThirteenLowFourthReduced.lean'
target.parent.mkdir(parents=True, exist_ok=True)
target.write_text(new)
inverse_path = D / 'INVERSE.json'
inverse_path.write_text(json.dumps({'old_source': pin(old), 'new_source': pin(new),
    'old_source_text': old, 'new_source_text': new,
    'added_private_helpers': helpers,
    'replacements': [{'old': before, 'new': after} for before, after in replacements],
    'whole_inverse_exact': True}, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'source': pin(new), 'path': str(target), 'inverse': pin(inverse_path.read_text())}))
