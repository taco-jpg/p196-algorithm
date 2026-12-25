from pathlib import Path
import difflib,hashlib,json

here=Path(__file__).parent
work=Path('/dev/shm/p196-exact506-completion37')
name='P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenLateHead'
original=(work/'lean'/Path(name.replace('.','/')+'.lean')).read_text()
assert hashlib.sha256(original.encode()).hexdigest()=='ca42c7cc6cfae58060895e9507d79709cdb638d27b1a32c7aa0b66c0fc3407c2'
changes=[
 ('      simp only [List.reverse_cons,exit_append,hRc,exitCarry,Nat.reduceAdd,Nat.reduceDiv]',
  '      rw [List.reverse_cons,exit_append]\n      simp only [hRc,exitCarry,Nat.reduceAdd,Nat.reduceDiv]'),
 ('            simp only [List.reverse_cons,exit_append,hwr,exitCarry,Nat.reduceAdd,Nat.reduceDiv]',
  '            rw [List.reverse_cons,exit_append]\n            simp only [hwr,exitCarry,Nat.reduceAdd,Nat.reduceDiv]')]
current=original
for before,after in changes:
 assert current.count(before)==1
 current=current.replace(before,after)
inverse=current
for before,after in reversed(changes):
 assert inverse.count(after)==1
 inverse=inverse.replace(after,before)
assert inverse==original
target=here/'RootEightPhaseTenTwoSevenLateHead.lean';assert not target.exists();target.write_text(current)
(here/'original_failed_source.lean.txt').write_text(original)
(here/'exact_delta.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True),current.splitlines(True),fromfile='original_ca42',tofile='one_outer_reverse_peel')))
p=work/'lean/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseTenTwoSevenLateHead/20261225T182907691951Z/receipt.json'
raw=p.read_bytes();r=json.loads(raw);assert r['passed'] is False and r['steps'][0]['exit_code']==1
(here/'original_builder_receipt.json').write_bytes(raw)
(here/'original_compile.log').write_bytes(p.with_name('compile.log').read_bytes())
report={'schema':'p196-completion37-two-seven-reverse-proof-repair/v1','status':'SOURCE_REPAIR_NATIVE_PENDING',
 'module':name,'original_source_sha256':hashlib.sha256(original.encode()).hexdigest(),
 'source_sha256':hashlib.sha256(current.encode()).hexdigest(),'source_utf8_bytes':len(current.encode()),
 'original_builder_receipt_sha256':hashlib.sha256(raw).hexdigest(),
 'observed_failure':'Two unsolved reverse-carry goals at original86:54 and135:57. Global recursive simp expanded the suffix carry before its proved equality could rewrite it.',
 'change':'At only h7r and h7wr, rewrite the single outer reverse/append first, then simplify with the exact existing hRc or hwr carry equality.',
 'all_headers_imports_options_and_other_bytes_exact':True,'exact_inverse':True,
 'resource_limits_changed':False,'compiler_calls_for_new_source':0,'checker_calls_for_new_source':0,
 'accepted_proofs_replayed':0,'p196_decided':False}
(here/'repair.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
