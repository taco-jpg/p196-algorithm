"""Find branch proofs using deterministic bounded searches over prefix replacements."""
import ctypes
import functools
import json
import sys
from pathlib import Path
from collections import Counter

def initialize(shared):
    global lib, function
    lib=ctypes.CDLL(str(Path(shared).resolve()))
    function=lib.collision
    function.argtypes=[ctypes.c_char_p,ctypes.c_int,ctypes.c_int,ctypes.c_int]
    function.restype=ctypes.c_char_p
last_time = 95

@functools.lru_cache(None)
def walk(hypotheses,limit=1000,depth=50,last=None):
    if last is None:
        last=last_time
    words=[p for edge in hypotheses for p in edge]
    out=function(' '.join(p or '_' for p in words).encode(),limit,depth,last)
    if not out:return None
    t,*moves=map(int,out.split())
    return [t,[['F'] if i==-1 else [words[i],words[i^1]] for i in moves]]

# Fixed heuristic pool. Omissions can only prevent discovery.
active=["l", "fk", "la", "fc", "m", "o", "kgo", "jd", "nh", "sh", "gkeeg", "pnjn", "hohcd", "hq", "el", "bf", "gn", "fa", "bg", "cpdc", "ijjpee", "fkhe", "gkee", "gf", "bb", "bq", "cg", "cj", "ck", "fg", "ga", "if", "jp", "jqh", "bhlk", "lapi", "hqogb", "pnjnc", "eejrll", "hohcdjn", "njkceoo", "pjdsbmea", "gljgqckhb", "bm", "cb", "cm", "co", "cp", "da", "dm", "ed", "fb", "fd", "ff", "fh", "gg", "gh", "ha", "jc", "kd", "pn", "cpd", "eeb", "fcf", "fck", "hoh", "njkc", "eejrl", "iiaba", "ijjpe", "qqacbr", "gooklqq", "pipehjh", "eebdgjkg", "iicgnjan", "qqengjch", "gfnmkeheb", "mlhgbjoic", "ba", "be", "bi", "bl", "ci", "cl", "db", "dc", "df", "dk", "dp", "ea", "fe", "fn", "ge", "hf", "hj", "ho", "ii", "jg", "jh", "km", "mq", "pc", "pl", "qq", "qs", "eej", "fca", "fcb", "fcc", "fcg", "gookl", "njkce", "gfnmkehe", "dfjnhlenk", "egmeijggj", "ncjomgapd", "egmeijggjd", "inejqsmmsg", "rgkjnsggrn", "rnjsdobjpn", "bd", "bj", "bk", "bp", "ca", "cn", "dr", "er", "fj", "gb", "gc", "go", "hb", "hc", "he", "hg", "hh", "ia", "ib", "ie", "ja", "jb", "jm", "jo", "ka", "ke", "kf", "kj", "kn", "ko", "mh", "mj", "nb", "nd", "nm", "bhb", "bhe", "bhg", "fch", "fcl", "fcp", "iia", "qqa", "eebd", "eejr", "gook", "iiab", "rjjkj", "pipehj", "eebdgjk", "pjdsbme", "gljgqckh", "holikplj", "inejqsmms"]
def direct(p,q):
    return walk(((p,q),),10000,80)
def available(p,b):
    return [q for q in b if p==q or not direct(p,q)]
plan=json.loads((Path(__file__).resolve().parents[1]/'fifth-state/plan.json').read_text())
def key(p,q):return tuple(sorted((p,q)))
def used(trace):
    return {key(*e) for e in trace[1] if len(e)==2}
def uses(tree):
    if isinstance(tree,list):return used(tree)
    p,children=next(iter(tree.items()))
    return set().union(*(uses(child)-{key(p,q)} for q,child in children.items()))
def node(p,children):
    for q,child in children.items():
        if key(p,q) not in uses(child):
            return child
    return {p:children}
def solve_case(k,w,cap=1250):
    b=plan[k]['basis']+[w]
    initial=(('m','pip'),) if k.startswith('fc') else ()
    tree=solve_basis(b,initial,cap,5,exclude_fixed=False)
    assert tree is not None
    return tree

def solve_basis(b,initial,cap,branch_limit,exclude_fixed=True):
    fixed={p for p,_ in initial} if exclude_fixed else set()
    dom={p:available(p,b) for p in active if p not in b and p not in fixed and len(available(p,b))<=6}
    def solve(forced,dom,level):
        v=walk(forced,10000,70)
        if v:return v
        rem=dict(dom)
        while True:
            chosen=None
            for p,possible in sorted(rem.items(),key=lambda x:(len(x[1]),len(x[0]),x[0])):
                if len(possible)<=1:
                    chosen=(p,possible);break
                filtered=[]
                for q in possible:
                    if not walk(forced+((p,q),),cap,60):filtered.append(q)
                rem[p]=filtered
                if len(filtered)<=1:
                    chosen=(p,filtered);break
            if chosen is None:break
            p,qs=chosen
            del rem[p]
            return extend(p,qs,forced,rem,level)
        if level>=branch_limit:return None
        nexts=sorted(rem,key=lambda p:(len(rem[p]),len(p),p))
        for p in nexts[:1 if level else 3]:
            children=extend(p,rem[p],forced,{u:v for u,v in rem.items() if p!=u},level+1)
            if children is not None:return children
        return None
    def extend(p,qs,forced,rest,level):
        children={}
        for q in dom[p]:
            extended=forced+((p,q),)
            if q not in qs:
                v=walk(extended,cap,60)
                # An earlier cut can have a shorter hypothesis list.
                if not v:
                    for i in reversed(range(len(forced))):
                        v=walk(forced[:i]+((p,q),),cap,60)
                        if v:break
                assert v,(p,q,forced)
            else:
                v=solve(extended,rest,level)
                if v is None:return None
            children[q]=v
        return node(p,children)
    tree=solve(initial,dom,0)
    assert tree is None or uses(tree).issubset(set(key(*p) for p in initial))
    return tree
def stats(tree):
    if isinstance(tree,list): return Counter({'leaves':1,'steps':len(tree[1])})
    p,children=next(iter(tree.items()))
    return sum((stats(c) for c in children.values()),Counter({p:1}))
def go(shared,output):
    initialize(shared)
    output=Path(output)
    output.mkdir(exist_ok=True,parents=True)
    result={}
    total=Counter()
    for k,case in plan.items():
        result[k]={}
        for w in case['rows']:
            tree=solve_case(k,w)
            result[k][w]=tree
            count=stats(tree);total.update(count)
            print(k,w,count,flush=True)
    print(total,flush=True)
    (output/'trees.json').write_text(json.dumps(result,indent=1)+'\n')
    all_basis=list(dict.fromkeys(p for k,case in plan.items() for p in case['basis']+list(case['rows'])))
    rows={}
    for p in sorted(set(total)-{'leaves','steps'}):
        rows[p]={}
        for q in all_basis:
            if q==p:continue
            v=direct(p,q)
            if v:
                rows[p][q]=str(v[0])+':'+''.join('F' if a==['F'] else 'L' if a==[p,q] else 'R' for a in v[1])
    print('rows',len(rows),'proofs',sum(map(len,rows.values())),flush=True)
    (output/'rows.json').write_text(json.dumps(rows,indent=1)+'\n')
if __name__=='__main__':go(*sys.argv[1:])
