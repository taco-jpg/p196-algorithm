from depth68 import *
from emit68_initial import fmt,code
from pathlib import Path
import re,sys

def split(name,t,base,dependency,proof,limit):
    # Top-level tree is shared. Per-block proof files depend on the
    # identical data module, so each check has a small replay footprint.
    up=name[0].upper()+name[1:]
    files=[]
    imports=lambda xs: ''.join('import '+x+'\n' for x in xs)
    header="""
namespace Fusion196.Forward
open SevenColumn.Certificate (RankTree)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 90000

"""
    end='end Fusion196.Forward\n'
    defs=[]
    subchecks=[]
    def tree(t):
        if not t:return 'RankTree.empty'
        m=len(t)//2
        w=t[m]
        return f'(.node {code(w)} {fmt(w)} 0\n {tree(t[:m])} {tree(t[m+1:])})'
    def build(t):
        m=len(t)//2
        w=t[m]
        if len(t)<=14:
            index=len(defs)
            title=f'{name}Piece{index}'
            defs.append(f'def {title} : RankTree :=\n  {tree(t)}\n')
            term=f'theorem {title}Ok : {title}.All (fun w _ => row7 {name} w = true) := by decide +kernel\n'
            subchecks.append((len(t),term))
            return title,title+'Ok'
        l,lp=build(t[:m])
        root=f'{name}Pivot{len(subchecks)}'
        subchecks.append((1,f'theorem {root} : row7 {name} {fmt(w)} = true := by decide +kernel\n'))
        r,rp=build(t[m+1:])
        return f'(.node {code(w)} {fmt(w)} 0 {l} {r})',f'⟨{lp},{root},{rp}⟩'
    top,expr=build(sorted(t))
    data=up+'Data'
    src=imports([dependency])+header+''.join(defs)+f'def {name}Tree : RankTree :=\n  {top}\ndef {name} (w : List Nat) := seen {name}Tree w || {base} w\n'+end
    Path(data+'.lean').write_text(src)
    files.append(data)
    groups=[]
    for k,term in subchecks:
        if not groups or groups[-1][0]+k>limit:groups.append([0,[]])
        groups[-1][0]+=k
        groups[-1][1].append(term)
    for j,(size,terms) in enumerate(groups):
        n=up+f'Part{j:02}'
        Path(n+'.lean').write_text(imports([data])+header+''.join(terms)+end)
        files.append(n)
    final=imports(files[1:])+header+f'theorem {name}_rows : {name}Tree.All (fun w _ => row7 {name} w = true) :=\n  {expr}\n'
    final+=f'theorem {name}_barrier : Barrier 7 {name} :=\n  extend7 {proof} {name}Tree {name}_rows\n'
    final+=f'#print axioms {name}_rows\n#print axioms {name}_barrier\n'+end
    Path(up+'.lean').write_text(final)
    files.append(up)
    Path(up+'.modules').write_text('\n'.join(files)+'\n')
    print(up,len(t),len(files),[g[0] for g in groups])

if __name__=='__main__':
    raw=json.loads(Path('survey68.json').read_text())
    roots=[(10,14,3,4,14,int(i),j) for i,r in raw.items() for j,x in enumerate(r) if x]
    upper,_=spread([w for w in roots if w[5]>=10])
    low,_=spread([w for w in roots if w[5]<2])
    rest,_=spread([w for w in roots if 2<=w[5]<10])
    assert len(upper|low|rest)==3123
    split('upper68',upper,'empty7','SevenBarrier','barrier_empty',64)
    split('lower68',low-upper,'upper68','Upper68','upper68_barrier',72)
    split('inner68',rest-low-upper,'lower68','Lower68','lower68_barrier',72)
