"""Turn path discovery into explicit partial rows and kernel-checkable transfers."""
import json
from pathlib import Path
from arrival import *

def unpack(s):
    return [ord(x)-97 for x in s[:-1]],None if s[-1]=='A' else 2*(ord(s[-1])-66)

def pack(w):
    return ''.join(chr(97+x) for x in w[0])+('A' if w[1] is None else chr(66+w[1]//2))

def hop(w):
    v,st=step(w)
    hs=[r[2] for r in st[1:]]
    return v,f'⟨{st[0][0]},{state(st[-1])},{render(hs)},{render(v[0][:len(w[0])])},{word(v)}⟩'

def parse(log):
    lines=iter(log.splitlines())
    for header in lines:
        a,b,k,d=map(int,header.split())
        result=next(lines).split()
        if result[0]=='NO_WITNESS': continue
        assert result[0]=='HIT'
        steps=[]
        for line in lines:
            x,y,j=line.split()
            if x=='start': break
            steps.append((unpack(x),unpack(y),int(j)))
        yield int(y),k,d,list(reversed(steps)),int(result[3]),unpack(result[4])

preamble="""import ArrivalCore
namespace Fusion196.Arrival
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.Loops Fusion196.Padded
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {N : Nat} {B : BooleanDFA N} {raw : Fin N → MonitorState → Bool}
    {rb : State → Fin N → Fin N → Bool} {f : TableFn}

"""
def build(f,t,k,d,steps,left,last):
    orbit=list(actual(t))
    w=orbit[t]
    length=len(w[0])
    label=str(t)
    out=f'def pos{t} : Word := {word(w)}\n'
    if t<=41:
        out+=f'''theorem pos{t}_forced (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.accepts pos{t} := early pass _ (by decide +kernel)

'''
    else:
        start=max(x for x in (41,59,74,96,109,118) if x<t)
        hops=[hop(orbit[j])[1] for j in range(start,t)]
        out+=f'private def hops{t} : List Hop := [\n  '+',\n  '.join(hops)+']\n'
        out+=f'''private theorem chain{t} : follows w{start} pos{t} hops{t} = true := by decide +kernel
theorem pos{t}_forced (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.accepts pos{t} := positive pass _ chain{t} (forced{start} pass)

'''
    rows={}
    actions=[]
    changes=[]
    for u,v,j in steps:
        assert w==u
        if u!=v:
            p,c=u
            assert j>=k and arrival(f,u)==arrival(f,v) and arrival(f,u)[0]==j
            y=v[0][j]
            assert p[j]%d==y%d and (p[:j]+[y]+p[j+1:],c)==v
            q=0
            for x in p[:j]:
                r=int(f[q,x])
                assert r!=165
                rows[q,x]=r
                q=r
            rows[q,p[j]]=rows[q,y]=165
            actions.append(f'.sub ⟨{render(p[:j])},{render(p[j+1:])},{p[j]},{y},{q},{cen(c)}⟩')
            changes.append(dict(before=pack(w),after=pack(v),index=j,q=q))
        w,z=hop(v)
        actions.append('.step '+z)
    for _ in range(left-1):
        w,z=hop(w)
        actions.append('.step '+z)
    assert w==last
    terminal=decode(w)
    pal=terminal+int(str(terminal)[::-1])
    assert str(pal)==str(pal)[::-1]
    data=dict(start=t,pairs=length,protected=k,mod=d,changes=changes,low=pack(w),palindrome=pal)
    out+=f'def entry{t} : Rows := [\n  '+',\n  '.join(f'(({q},{x}),{r})' for (q,x),r in rows.items())+']\n\n'
    out+=f'private def path{t} : List Action := [\n  '+',\n  '.join(actions)+']\n\n'
    out+=f'''private theorem route{t} : certify entry{t} {length} {k} {d} pos{t} path{t} = true := by decide +kernel
theorem detects{t} (pass : checkBooleanCertificate196 B raw rb = true) (h : Agrees f entry{t}) :
    ¬ Blind B.toDFA.accepts f {length} {k} {d} :=
  refute pass h _ _ route{t} (pos{t}_forced pass)
#print axioms detects{t}

'''
    if len(changes)==1:
        a=changes[0]
        j=a['index']
        p,c=unpack(a['before'])
        b=unpack(a['after'])
        out+=f'''theorem fork{t} (pass : checkBooleanCertificate196 B raw rb = true) :
    B.toDFA.run B.toDFA.start {render(p[:j+1])} ≠
      B.toDFA.run B.toDFA.start {render(b[0][:j+1])} := by
  intro eq
  have hz : B.toDFA.accepts {word(b)} :=
    Fusion196.splice B.toDFA (a:={render(p[:j+1])}) (b:={render(b[0][:j+1])})
      {word((p[j+1:],c))} eq (pos{t}_forced pass)
  have checked : certify [] 0 0 1 {word(b)} path{t}.tail = true := by decide +kernel
  have h : Agrees (fun _ _ => 0) [] := by intro q x r he; simp at he
  apply refute pass h _ _ checked hz
  intro p s x y q c _ _ _ _ _ _ _ ho
  contradiction
#print axioms fork{t}

'''
    return out,data

def main():
    f=loadfilter(sys.argv[1])
    r=list(parse(Path('arrival-search.log').read_text()))
    s=preamble
    results=[]
    for path in r:
        t,data=build(f,*path)
        s+=t
        results.append(data)
    Path('ArrivalCases.lean').write_text(s+'end Fusion196.Arrival\n')
    Path('arrival-witnesses.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__': main()
