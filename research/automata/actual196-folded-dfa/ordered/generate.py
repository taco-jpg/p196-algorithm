"""Replay the decimal swaps and generate their Lean proof data."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'adjacent'))
from verify import first_pal, fold, realize, step

def pairs(s):
    return '[' + ','.join(str(ord(c)-97) for c in s) + ']'

def word(s):
    center = 'none' if s[-1] == 'A' else 'some ' + str(2*(ord(s[-1])-66))
    return '⟨' + pairs(s[:-1]) + ', ' + center + '⟩'

def generate(source, output):
    modules = []
    cases = []
    out = Path(output)
    out.mkdir(exist_ok=True)
    n = 196
    orbit = [n]
    for _ in range(95):
        n = step(n)
        orbit.append(n)
    records = Path(source).read_text().splitlines()
    assert records[0].split() == ['trials', '18229', 'found', '43']
    for line in records[1:]:
        letters, time, cut, distance, u, v = line.split()
        time, cut, distance = map(int,(time,cut,distance))
        assert u == fold(orbit[time])
        x,y = u[cut:cut+2]
        assert letters == ''.join(sorted(x+y))
        assert v == u[:cut]+y+x+u[cut+2:]
        end = first_pal(realize(v), distance)
        seq = []
        n = realize(v)
        for _ in range(distance):
            n = step(n)
            seq.append(word(fold(n)))
        assert step(n) == end
        head, tail = pairs(u[:cut]), word(u[cut+2:])
        a,b = ord(x)-97,ord(y)-97
        l,r = sorted((a,b))
        label = f'pair{l:02d}_{r:02d}'
        direct = 'h _' if a < b else '(h _).symm'
        cases.append((l,r,label,f"""
theorem {label}_ordered {{N : Nat}} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start {head}) {a}) {b} ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start {head}) {b}) {a} :=
  distinguish B raw rb pass {head} {a} {b} {tail}
    ["""+',\n     '.join(seq)+f"""] (by decide +kernel) (by decide +kernel)

theorem {label} {{N : Nat}} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) : ¬ Commutes B.toDFA {l} {r} := by
  intro h
  exact {label}_ordered B raw rb pass ({direct})
"""))
    assert sorted({(a,b) for a,b,_,_ in cases}) == [(a,b) for a,b,_,_ in cases]
    pre='P196.Automata.Actual196.FoldedDFA.AdjacentSwaps.'
    body="""
/-! Concrete arithmetic paths for the adjacent swap obstructions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000
"""
    for i in range(0,len(cases),6):
        name=f'Witnesses{i//6}'
        modules.append(name)
        (out/(name+'.lean')).write_text(
            f'import {pre}Core\n'+body+''.join(data for _,_,_,data in cases[i:i+6])
            +'\nend Fusion196.AdjacentSwaps\n')
    edges='['+', '.join(f'({a}, {b})' for a,b,_,_ in cases)+']'
    conclusion=f"""
def forcedPairs : List (Nat × Nat) :=
  {edges}

/-- Every listed pair fails to commute in every passing machine. -/
theorem all_required {{N : Nat}} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true)
    (edge : Nat × Nat) (member : edge ∈ forcedPairs) :
    ¬ Commutes B.toDFA edge.1 edge.2 := by
  simp only [forcedPairs, List.mem_cons, List.not_mem_nil, or_false] at member
"""
    conclusion+='  rcases member with '+' | '.join('rfl' for _ in cases)+'\n'
    conclusion+=''.join(f'  · exact {label} B raw rb pass\n' for _,_,label,_ in cases)
    conclusion+='\n#print axioms all_required\nend Fusion196.AdjacentSwaps\n'
    (out/'All.lean').write_text(''.join(f'import {pre}{name}\n' for name in modules)+body+conclusion)

if __name__ == '__main__':
    generate(sys.argv[1],sys.argv[2])
