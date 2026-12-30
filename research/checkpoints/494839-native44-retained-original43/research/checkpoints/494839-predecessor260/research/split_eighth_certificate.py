from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
wide=(ROOT/'native/five_eighth_algebra_namespace_repair/SOURCE.lean.txt').read_text()
assert hashlib.sha256(wide.encode()).hexdigest()=='a0320566c5594aa43a63de5ae6b833c12c2e4b7fc3fc355165092287c49b6efb'
choices={tuple(map(int,k.split(','))):v for k,v in json.loads((ROOT/'research/return_five_eighth_result.json').read_text())['surviving_eighth'].items()}
dest=ROOT/'source/P196/W20ScalarT240'
records={}
def save(name,text):
    p=dest/(name+'.lean');p.write_text(text);b=text.encode()
    records[name]={'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
prefix=wide[:wide.index('theorem eighth_at_')]
save('Terminal0FiveEighthDefinitions',prefix+'#print axioms eighthChoices\n#print axioms EighthGate\nend W20ScalarT240.Terminal0FiveEighth\n')
imports=[]
for (y,z),ws in choices.items():
    name=f'Terminal0FiveEighthCase{y}_{z}'
    imports.append('import P196.W20ScalarT240.'+name)
    lines=['import P196.W20ScalarT240.Terminal0FiveEighthDefinitions','',
      'namespace W20ScalarT240.Terminal0FiveEighth',
      'set_option autoImplicit false','set_option Elab.async false',
      'set_option maxHeartbeats 8000000','set_option maxRecDepth 100000','',
      f'theorem eighth_at_{y}_{z} : ∀ w : Fin 19, ∀ a b c d e : Fin 2,',
      f'    EighthGate ({y} : Fin 19) ({z} : Fin 19) w a b c d e := by',
      '  intro w','  have wb := w.isLt',
      '  have cover : '+' ∨ '.join(f'w.val={k}' for k in range(19))+' := by omega',
      '  rcases cover with '+' | '.join('h' for k in range(19))]
    for k in range(19):
        lines.extend([f'  · have eq : w=({k} : Fin 19) := Fin.ext h','    subst w'])
        if k in ws:
            lines.extend(['    intro a b c d e',f'    exact fun _ _ _ => (by decide : ({k} : Nat) ∈ eighthChoices {y} {z})'])
        else:
            lines.append(f'    exact (by decide +kernel : ∀ a b c d e : Fin 2, EighthGate ({y} : Fin 19) ({z} : Fin 19) ({k} : Fin 19) a b c d e)')
    lines.extend(['',f'#print axioms eighth_at_{y}_{z}','end W20ScalarT240.Terminal0FiveEighth',''])
    save(name,'\n'.join(lines))
dispatch=wide[wide.index('theorem eighth_certificate'):wide.index('#print axioms eighth_at_')]
main='\n'.join(imports)+'''

namespace W20ScalarT240.Terminal0FiveEighth
open Terminal0FiveSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

'''+dispatch+'#print axioms eighth_certificate\nend W20ScalarT240.Terminal0FiveEighth\n'
save('Terminal0FiveEighthAlgebra',main)
(ROOT/'EIGHTH_SPLIT_PINS.json').write_text(json.dumps(records,indent=2)+'\n')
print(json.dumps(records))
