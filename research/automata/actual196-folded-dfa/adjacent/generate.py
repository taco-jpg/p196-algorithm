"""Write exact decimal histories and the checked substitutions for two selected trials."""
from pathlib import Path
import sys
from collections import Counter
prefix='P196.Automata.Actual196.FoldedDFA.AdjacentCounts.'
out=Path(sys.argv[1])
out.mkdir(exist_ok=True)
def step(n):return n+int(str(n)[::-1])
def fold(n):
    s=str(n)
    return ''.join(chr(97+int(s[i])+int(s[-1-i])) for i in range(len(s)//2))+('A' if len(s)%2==0 else chr(66+int(s[len(s)//2])))
def value(w):
    a=[ord(x)-97 for x in w[:-1]]
    mid=[] if w[-1]=='A' else [(ord(w[-1])-66)*2]
    v=0
    for x in a+mid+a[::-1]:v=10*v+x
    return v
def nextw(w):return fold(value(w))
def emit(w):
    a=','.join(str(ord(c)-97) for c in w[:-1])
    b='none' if w[-1]=='A' else f'some {2*(ord(w[-1])-66)}'
    return '⟨['+a+'], '+b+'⟩'
def tags(w,p):return Counter((i%p,x,y) for i,(x,y) in enumerate(zip(w[:-1],w[1:-1])))
def flags(w,h):
    s=[]
    for i in range(h):
        v=value(w); s.append(str(v)==str(v)[::-1]);w=fold(v)
    return s
def write(name,imports,body):
    hdr=''.join('import '+prefix+i+'\n' for i in imports)
    hdr+='''
/-! Generated arithmetic data. Every transition and substitution is checked in Lean. -/
namespace Fusion196.LocalCounts
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 50000

'''
    (out/(name+'.lean')).write_text(hdr+body+'\nend Fusion196.LocalCounts\n')
def chain(title,w,d,bad=False):
    start=w
    data=[]
    for i in range(d):
        w=nextw(w)
        data.append(emit(w))
    seq='[\n  '+',\n  '.join(data)+']'
    f='checkBadChain' if bad else 'checkForwardChain'
    s=f'def {title} : List Word := {seq}\n\n'
    s+=f'theorem {title}_check : {f} {emit(start)} {title} = true := by decide +kernel\n'
    return w,s
seed='hK'
w,base=chain('to95',seed,95)
assert w==fold(__import__('functools').reduce(lambda n,i:step(n),range(95),196))
base+=f'''
theorem actual95 {{A : Word → Prop}} (I : Invariant A) : A {emit(w)} :=
  along I _ _ to95_check I.seed _ (by decide +kernel)
'''
write('Orbit95',['LocalCounts'],base)
def path(filename,key,e,p,m,h):
    lines=Path(filename).read_text().splitlines()
    rows=[row.split() for row in lines[1:]]
    indices=[int(a[0]) for a in rows]
    assert lines[0].startswith('FOUND') and indices[0]==95 and int(lines[0].split()[-1])==h
    proof=['  have initial := actual95 I']
    parts=[]
    src=''
    for i,(t,u,v) in enumerate(rows):
        assert (i!=0 or u==w) and len(u)==len(v) and u[-1]==v[-1]
        assert v[:e]==u[:e] and v[-e-1:-1]==u[-e-1:-1]
        assert tags(u,p)==tags(v,p) and value(u)%m==value(v)%m
        assert flags(u,h)==flags(v,h)==[False]*h
        nm=key+str(i)
        src+=f'theorem trade{nm} : Ready {emit(u)} ∧ Ready {emit(v)} ∧\n    Match {e} {p} {m} {h} {emit(u)} {emit(v)} := by decide +kernel\n\n'
        bad=i+1==len(rows)
        d=h if bad else indices[i+1]-int(t)
        z,seg=chain('steps'+nm,v,d,bad)
        src+=seg
        prev='initial' if not i else f'h{i}'
        proof.append(f'  have r{i} := stable _ _ trade{nm}.1 trade{nm}.2.1 trade{nm}.2.2 {prev}')
        if bad:
            assert flags(z,1)==[True]
            proof.append(f'  exact impossible I _ _ steps{nm}_check r{i}')
            print(key,'last substitution',t,'first palindrome after',d+1,'additions:',value(z))
        else:
            assert z==rows[i+1][1]
            proof.append(f'  have h{i+1} := along I _ _ steps{nm}_check r{i} {emit(z)} (by decide +kernel)')
        if i%2==1 or bad:
            name=key+'Part'+str(i//2)
            write(name,['LocalCounts'],src)
            parts.append(name)
            src=''
    body=f'''/-- An invariant must distinguish admissible words agreeing on the entire stated record. -/
theorem excludes{key} {{A : Word → Prop}} (I : Invariant A) : ¬ Stable {e} {p} {m} {h} A := by
  intro stable
'''+'\n'.join(proof)+'\n\n#print axioms excludes'+key+'\n'
    write(key,['Orbit95']+parts,body)
path('more/2-4-4-6.log','PhaseFour',4,4,9999,20)
path('trial/2-8-1-0.log','EightEnds',8,1,9,27)
write('Boolean',['PhaseFour','EightEnds'],'''/-- Both restrictions hold for every passing automaton, independently of its size. -/
theorem both_required {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    (¬ Stable 4 4 9999 20 B.toDFA.accepts) ∧ (¬ Stable 8 1 9 27 B.toDFA.accepts) :=
  ⟨excludesPhaseFour (of_boolean B raw rb pass), excludesEightEnds (of_boolean B raw rb pass)⟩

#print axioms both_required
''')
