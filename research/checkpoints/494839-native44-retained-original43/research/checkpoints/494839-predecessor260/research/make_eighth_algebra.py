from pathlib import Path
import json,hashlib
ROOT=Path(__file__).resolve().parent
data=json.loads((ROOT/'research/return_five_eighth_result.json').read_text())
choices={tuple(map(int,k.split(','))):v for k,v in data['surviving_eighth'].items()}
out=['''import P196.W20ScalarT240.Terminal0FiveSeventhAlgebra
import P196.W20ScalarT240.Terminal5ThreeNineClosedProfile

namespace W20ScalarT240.Terminal0FiveEighth
open ExceptionalPrefix Terminal76Boundary Terminal0FiveTail Terminal0FiveSeventh Terminal5ThreeNineClosedProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def eighthChoices (y z : Nat) : List Nat :=
  match y,z with''']
for (y,z),ws in choices.items():out.append(f'  | {y},{z} => [{",".join(map(str,ws))}]')
out+=['  | _,_ => []','',
'''def row0 (y z w : Fin 19) : List Nat := [17,3,6,10,5,y.val,z.val,w.val]''']
bits='abcde'
for t in range(5):
    args=' '.join(bits[:t+1]);prior='row0 y z w' if t==0 else f'row{t} y z w '+ ' '.join(bits[:t])
    out.append(f'def row{t+1} (y z w : Fin 19) ({args} : Fin 2) : List Nat :=\n  (step {t} ({prior}) {bits[t]}.val).take {6 if t==4 else 7}')
out+=['','def EighthGate (y z w : Fin 19) (a b c d e : Fin 2) : Prop :=',
      '  FiveTailCuts y.val (Terminal9FourNineSmall.highTwo (row0 y z w) 6 a.val)']
for t in range(1,5):
    args=' '.join(bits[:t]);out.append(f'    (Terminal9FourNineSmall.highTwo (row{t} y z w {args}) 5 {bits[t]}.val)'+(' →' if t==4 else ''))
out+=['''  (row5 y z w a b c d e).take 4=[7,10,3,9] →
  ClosedSixthProfile ((row5 y z w a b c d e).getD 4 0)
    ((row5 y z w a b c d e).getD 5 0) → w.val ∈ eighthChoices y.val z.val

noncomputable instance (y z w : Fin 19) (a b c d e : Fin 2) :
    Decidable (EighthGate y z w a b c d e) := by
  letI (n A B C D E : Nat) : Decidable (FiveTailCuts n A B C D E) := by
    unfold FiveTailCuts
    infer_instance
  letI (n m : Nat) : Decidable (ClosedSixthProfile n m) := by
    unfold ClosedSixthProfile
    infer_instance
  unfold EighthGate
  infer_instance
''']
for y,z in choices:
    out.append(f'theorem eighth_at_{y}_{z} : ∀ w : Fin 19, ∀ a b c d e : Fin 2,\n    EighthGate ({y} : Fin 19) ({z} : Fin 19) w a b c d e := by decide\n')
out+=['''theorem eighth_certificate (y z w : Fin 19) (a b c d e : Fin 2)
    (hy : y.val=9 ∨ y.val=16 ∨ y.val=18) (hz : SeventhResult y.val z.val) :
    EighthGate y z w a b c d e := by
  rcases hy with h | h | h''']
for y,proj in [(9,'.1'),(16,'.2.1'),(18,'.2.2')]:
    zs=[z for yy,z in choices if yy==y]
    out += [f'  · have eq : y=({y} : Fin 19) := Fin.ext h','    subst y',f'    have cover := hz{proj} rfl','    rcases cover with '+' | '.join('h' for z in zs)]
    for z in zs:
        out += [f'    · have eq : z=({z} : Fin 19) := Fin.ext h','      subst z',f'      exact eighth_at_{y}_{z} w a b c d e']
out+=['']+[f'#print axioms eighth_at_{y}_{z}' for y,z in choices]+['#print axioms eighth_certificate','end W20ScalarT240.Terminal0FiveEighth','']
p=ROOT/'source/P196/W20ScalarT240/Terminal0FiveEighthAlgebra.lean';p.write_text('\n'.join(out));b=p.read_bytes()
print(json.dumps({'source':str(p),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b),'fixed_cases':len(choices)}))
