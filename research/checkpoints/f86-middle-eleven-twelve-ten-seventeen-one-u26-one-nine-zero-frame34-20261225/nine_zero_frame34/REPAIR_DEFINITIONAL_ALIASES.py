import hashlib, json, pathlib, shutil

root = pathlib.Path(__file__).resolve().parent
module = 'SeventeenOneU26OneNineZeroFrame34'
source = root / (module + '.lean')
before = source.read_text()
audit = (root / (module + 'Audit.lean')).read_bytes()
receipt = json.loads((root / 'LEAN_VERIFICATION.json').read_text())
assert receipt['status'] == 'FAILED' and len(receipt['stages']) == 1
assert receipt['stages'][0]['returncode'] == 1
assert not (root / (module + '.olean')).exists()
history = root / 'failed_attempt1'
history.mkdir()
for p in root.iterdir():
    if p.is_file() and p.name != pathlib.Path(__file__).name:
        shutil.copy2(p, history / p.name)
ops = [
('  have q34 : Q U L 34=0 := bound_not_one _ (eq34.le.trans rb35) (future.2.1 q33)',
 '  have q34le : Q U L 34≤1 := by rw [eq34]; exact rb35\n  have q34 : Q U L 34=0 := bound_not_one _ q34le (future.2.1 q33)'),
('  let C := nextColumns B (L+1)\n  have bn33',
 '  let C := nextColumns B (L+1)\n  have bn32B : B 32=9 := bn32\n  have bl32B : carry B 32=0 := bl32\n  have cl32C : carry C 32=1 := cnlow32\n  have bn33'),
('  have bl33 : carry B 33=0 := by rw [row_low B 32,bn32,bl32]',
 '  have bl33 : carry B 33=0 := by rw [row_low B 32,bn32B,bl32B]'),
('    rw [bn34] at he\n    have bit := row_bit B (L+1) ((L+1)-35) hB (Nat.sub_le _ _)\n    exact he.trans (Nat.div_eq_of_lt (by omega))',
 '    change carry B ((L+1)-34)=(B 34+carry B ((L+1)-35))/10 at he\n    rw [bn34] at he\n    have bit := row_bit B (L+1) ((L+1)-35) hB (Nat.sub_le _ _)\n    exact he.trans (Nat.div_eq_of_lt (by omega))'),
('      rw [bn33] at he\n      have bit := row_bit B (L+1) ((L+1)-34) hB (Nat.sub_le _ _)\n      have bh33 : carry B ((L+1)-33)=1 := by omega\n      simpa only [C,bn32,bl32,bh33] using row_ng B (L+1) 32 hB (Nat.lt.step h32L) hcB\n    rw [row_low C 32,cn32,cnlow32]',
 '      change carry B ((L+1)-33)=(B 33+carry B ((L+1)-34))/10 at he\n      rw [bn33,bh34] at he\n      have bh33 : carry B ((L+1)-33)=1 := he\n      simpa only [C,bn32B,bl32B,bh33] using row_ng B (L+1) 32 hB (Nat.lt.step h32L) hcB\n    rw [row_low C 32,cn32,cl32C]')
]
after = before
for old, new in ops:
    assert after.count(old) == 1
    after = after.replace(old,new,1)
inverse = after
for old,new in reversed(ops):
    assert inverse.count(new) == 1
    inverse = inverse.replace(new,old,1)
assert inverse == before
public_header = json.loads((root/'PUBLIC_TYPES.json').read_text())['complete_source_header']
assert before.count(public_header) == after.count(public_header) == 1
source.write_text(after)
assert (root / (module + 'Audit.lean')).read_bytes() == audit
delta = {'schema':1,'status':'EXACT_PROOF_NORMALIZATION_ONLY',
 'failure':receipt,'source_before_sha256':hashlib.sha256(before.encode()).hexdigest(),
 'source_after_sha256':hashlib.sha256(after.encode()).hexdigest(),
 'operations':[{'before':a,'after':b} for a,b in ops],
 'inverse_exact':True,'audit_unchanged':True,'public_statement_unchanged':True,
 'qualification':'Unavailable Eq.le projection replaced by equality rewriting; definitionally equal B/C aliases and numeral carry indices made explicit. No mathematical premise added.'}
(root/'PROOF_NORMALIZATION_DELTA.json').write_text(json.dumps(delta,indent=2)+'\n')
for name in ['LEAN_VERIFICATION.json','compile.log','compile.resource.json']:
    (root/name).unlink()
print(json.dumps({'operations':len(ops),'source_bytes':len(after.encode()),'inverse_exact':True}))
