"""Search exchanges of subpaths that preserve projected factor histograms."""
import argparse
from collections import defaultdict
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"monitor-refinement"))
from suffix_search import edge_path, ordinary, projection, step
from window_bound import orbit


def palindrome_distance(word, bound):
    n=ordinary(word)
    for i in range(1,bound+2):
        n=step(n)
        digits=str(n)
        if digits==digits[::-1]:
            return i
    return 0


def substitutions(table, word, order, parity, span, min_prefix=0, min_suffix=0):
    tokens=edge_path(table,word)
    n=len(tokens)
    states=[0]+[table[e] for e in tokens]
    groups=defaultdict(list)
    keys={}
    for j in range(order-1,n+1):
        key=(states[j],j%2 if parity else 0,tuple(tokens[j-order+1:j]))
        keys[j]=key
        groups[key].append(j)
    tried=set()
    for a in range(max(order-1,min_prefix),n-1):
        for c in groups[keys[a]]:
            if not a < c < min(n-min_suffix,a+span):
                continue
            for b in range(a+1,c+1):
                for d in groups[keys[b]]:
                    if not c < d <= min(n-min_suffix,a+span):
                        continue
                    w=word[:a]+word[c:d]+word[b:c]+word[a:b]+word[d:]
                    if w!=word and w not in tried:
                        tried.add(w)
                        yield a,n-d,w


def exchange(table, terms, depth, span, order, parity):
    tested=negative=0
    records={}
    for t,word in enumerate(orbit(terms)):
        for prefix,suffix,w in substitutions(table,word,order,parity,span):
            tested+=1
            count=palindrome_distance(w,depth)
            if count:
                negative+=1
                records.setdefault((prefix,suffix),(t,count,w))
    print(terms,depth,span,order,int(parity),tested,negative)
    for (prefix,suffix),(t,count,word) in sorted(records.items()):
        print(t,count,prefix,suffix,word)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("table",type=Path)
    for name in ("terms","depth","span","order","parity"):
        p.add_argument(name,type=int)
    a=p.parse_args()
    assert a.terms>0 and a.depth>=0 and a.span>=2 and a.order>=2 and a.parity in (0,1)
    exchange(projection(a.table),a.terms,a.depth,a.span,a.order,a.parity)
