"""Untrusted producer. Lean checks every complete inverse row on the original predicate."""
from depth68 import *
import sys

def code(w):
    x=1
    for i in w:x=x*19+i
    return x

def fmt(w):return json.dumps(w,separators=(',',':'))

def emit(name,t,base,dependency,proof):
    def tree(t):
        if not t:return 'RankTree.empty'
        w=t[len(t)//2]
        return f'(.node {code(w)} {fmt(w)} 0\n {tree(t[:len(t)//2])} {tree(t[len(t)//2+1:])})'
    a='''import '''+dependency+'''
namespace Fusion196.Forward
open SevenColumn.Certificate (RankTree)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

'''
    # A balanced order keeps all lookups logarithmic. Each node still
    # checks its exact word, without any injectivity or sort assumption.
    pieces=[]
    def factor(t):
        if len(t)<=15:
            i=len(pieces)
            pieces.append(t)
            return name+'Sub'+str(i),'piece'+name+str(i)
        h=len(t)//2
        w=t[h]
        left,l=factor(t[:h]);right,r=factor(t[h+1:])
        return f'(.node {code(w)} {fmt(w)} 0 {left} {right})',f'⟨{l},by decide +kernel,{r}⟩'
    structure,expr=factor(sorted(t))
    for i,part in enumerate(pieces):a+=f'def {name}Sub{i} : RankTree :=\n  {tree(part)}\n'
    a+=f'def {name}Tree : RankTree :=\n  {structure}\n'
    a+=f'def {name} (w : List Nat) := seen {name}Tree w || {base} w\n'
    for i in range(len(pieces)):
        a+=f'private theorem piece{name}{i} : {name}Sub{i}.All (fun w _ => row7 {name} w = true) := by\n  decide +kernel\n'
    a+=f'theorem {name}_rows : {name}Tree.All (fun w _ => row7 {name} w = true) :=\n  {expr}\n'
    a+=f'theorem {name}_barrier : Barrier 7 {name} :=\n  extend7 {proof} {name}Tree {name}_rows\n'
    a+=f'#print axioms {name}_rows\n#print axioms {name}_barrier\nend Fusion196.Forward\n'
    fname=name[0].upper()+name[1:]+'.lean'
    Path(fname).write_text(a)
    print(fname,len(t),len(pieces),len(a.encode()))

if __name__=='__main__':
    raw=json.loads(Path('survey68.json').read_text())
    roots=[(10,14,3,4,14,int(i),j) for i,r in raw.items() for j,x in enumerate(r) if x]
    upper,_=spread([w for w in roots if w[5]>=10])
    low,_=spread([w for w in roots if w[5]<2])
    rest,_=spread([w for w in roots if 2<=w[5]<10])
    assert len(upper|low|rest)==3123
    emit('upper68',upper,'empty7','SevenBarrier','barrier_empty')
    emit('lower68',low-upper,'upper68','Upper68','upper68_barrier')
    emit('inner68',rest-low-upper,'lower68','Lower68','lower68_barrier')
