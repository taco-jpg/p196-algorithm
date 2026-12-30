"""Generate loop trials using decimal carries. The resulting proofs are checked in Lean."""
from pathlib import Path
from context import fold,value,orbit
def vec(v):return '['+','.join(map(str,v))+']'
def center(c):return 'none' if c=='A' else f'some {2*(ord(c)-66)}'
def pairs(w):return [ord(c)-97 for c in w]
def state(v):
    g,l,h,d,s=v
    return f'⟨{g},{l},{h},{d},{str(s).lower()}⟩'
def step(w):
    a=pairs(w[:-1]);n=len(a)
    z=a+([] if w[-1]=='A' else [2*(ord(w[-1])-66)])+a[::-1]
    L=len(z);cr=[0]
    for v in z:cr.append((v+cr[-1])//10)
    g=cr[-1]
    S=[(g,cr[j],cr[L-j],(-1 if not g else (1 if not j else (z[L-j]+cr[L-j])%10)),j>0) for j in range(n+1)]
    out=fold(value(w))
    return out,S
def trial(a):
    x,cost,t,i,w,r,b=a
    assert real[t]==w
    for pad in range(1,24):
        for left in range(pad+1):
            v=w[:i]+chr(97+x)*pad+w[i:];j=i+left;paths=[]
            if not j:continue
            for d in range(r):
                z,S=step(v);g,l,h,delay,_=S[j]
                letter=ord(v[j-1])-97
                if v[j-1]!=v[j] or S[j-1]!=S[j]:break
                if not (g==0 or delay==(letter+h)%10):break
                high=[s[2] for s in S[1:]]
                e=pairs(z[j:len(v)-1])
                spec=f'⟨{g},{state(S[j])},{state(S[-1])},{vec(high[:j])},{vec(high[j:])},{vec(e)}⟩'
                strip=f'⟨{vec(pairs(z[:j]))},{ord(z[j-1])-97},{vec(pairs(z[j:-1]))},{center(z[-1])}⟩'
                paths.append(f'({spec},{strip})')
                v=z
            else:
                if max(v[:-1])>'j' or v[-1]>'F':continue
                return f'⟨{vec(pairs(w[:i]))},{vec(pairs(w[i:-1]))},{center(w[-1])},{left},{pad-left},\n    ['+',\n     '.join(paths)+']⟩',pad
    return None,0
real=dict(orbit(156))
rows=[]
for L in Path('pumps.out').read_text().splitlines():
    x,co,t,i,w,r,b=L.split()
    rows.append([int(x),int(co),int(t),int(i),w,int(r),int(b)])
src='''import NoReturn

/-! Concrete return obstructions for letters zero through seventeen.
    The variable number of repetitions is quantified in NoReturn. -/
namespace Fusion196.Loops
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 3500000

'''
for x in range(18):
    ok=[]
    for a in sorted(rows):
        if a[0]!=x or a[2]>41:continue
        out,k=trial(a)
        if out:ok.append((len(out)+a[2]*3,k,a,out))
    _,k,a,out=min(ok)
    print(x,a[2],a[3],a[4],a[5],k)
    src+=f'def case{x} : Trial := {out}\n'
    src+=f'theorem legal{x} : valid {x} case{x} = true := by decide +kernel\n\n'
src+='''/-- Every letter from 0 through 17 must merge two distinct states.
    No assertion about the letter 18 or the existence of a certificate. -/
theorem forced_collisions {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) (x : Nat) (hx : x < 18) :
    ¬ injectiveLetter B.toDFA x := by
'''
for x in range(18):
    src+=f'  by_cases h{x} : x = {x}\n  · subst x\n    exact noninjective pass case{x} legal{x}\n'
src+='  omega\n\n#print axioms forced_collisions\nend Fusion196.Loops\n'
Path('lean/Letters.lean').write_text(src)
