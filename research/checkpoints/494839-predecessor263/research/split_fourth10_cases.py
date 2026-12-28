from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
old=(ROOT/'native/fourth10_algebra_first/SOURCE.lean.txt').read_text()
receipt=json.loads((ROOT/'native/fourth10_algebra_first/RECEIPT.json').read_text())
assert receipt['status']=='FAIL_OR_TIMEOUT' and receipt['exit_code']==-9 and receipt['object_sha256'] is None
OUT=ROOT/'source/P196/W20ScalarT240'
namespace='W20ScalarT240.Terminal9FourTenProfile'
defs=old[:old.index('theorem at_0')]+f'#print axioms TenResult\n#print axioms TenGate\nend {namespace}\n'
(OUT/'Terminal9FourTenProfileDefinitions.lean').write_text(defs)
pins=[]
def record(p):
 b=p.read_bytes();pins.append({'module':p.stem,'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()})
record(OUT/'Terminal9FourTenProfileDefinitions.lean')
opts='set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n'
for p in range(19):
 s=f'import P196.W20ScalarT240.Terminal9FourTenProfileDefinitions\n\nnamespace {namespace}\n'+opts+'\n'
 s+=f'theorem at_{p} : ∀ a b c d e f g h i : Fin 2, TenGate {p} a b c d e f g h i := by\n'
 wanted=1 if p in (1,3,15) else 0 if p in (4,6,9,11) else None
 if p==8:s+='  intro a b c d e f g h i _ _ _ _\n  exact Or.inr (Or.inr rfl)\n'
 elif wanted is None:s+='  decide +kernel\n'
 else:
  s+='''  intro a
  have hbound : a.val<2 := a.isLt
  have ha : a=(0 : Fin 2) ∨ a=(1 : Fin 2) := by
    by_cases hz : a.val=0
    · exact Or.inl (Fin.ext hz)
    · exact Or.inr (Fin.ext (by omega))
  rcases ha with ha | ha
'''
  for value in (0,1):
   s+='  · subst a\n'
   if value==wanted:
    s+=f'    intro b c d e f g h i _ _ _ _\n    change TenResult {p} {value}\n    unfold TenResult\n    decide\n'
   else:s+='    decide +kernel\n'
 s+=f'\n#print axioms at_{p}\nend {namespace}\n'
 path=OUT/f'Terminal9FourTenProfileCase{p}.lean';path.write_text(s);record(path)
dispatch=old[old.index('theorem ten_certificate'):old.index('#print axioms at_0')]
main=''.join(f'import P196.W20ScalarT240.Terminal9FourTenProfileCase{p}\n' for p in range(19))
main+=f'\nnamespace {namespace}\n'+opts+'\n'+dispatch+f'#print axioms ten_certificate\nend {namespace}\n'
path=OUT/'Terminal9FourTenProfileAlgebra.lean';path.write_text(main);record(path)
(ROOT/'FOURTH10_SPLIT_PINS.json').write_text(json.dumps({'original':receipt['source_git_blob'],'observed_outcome':'exit-9 at208.6588s,empty output,no object; cause unconfirmed','unchanged':'all definitions, public case/certificate types, options and resource limits','repair':'separate source process per case; allowed carry branches proved directly; excluded branches use ordinary kernel decision','files':pins},indent=2)+'\n')
print(json.dumps(pins))
