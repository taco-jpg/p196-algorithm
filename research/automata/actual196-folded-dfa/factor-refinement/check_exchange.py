"""Check projected factor histograms and literal decimal refutations."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"monitor-refinement"))
from window_bound import orbit
from suffix_search import edge_path, ordinary, projection, step


def factors(tokens, order, parity):
    return Counter(((i%2 if parity else 0),tuple(tokens[i-order+1:i+1]))
                   for i in range(order-1,len(tokens)))


def check(base, path):
    level=int(path.stem[-1])
    table=projection(base/f"filter{level}.dfa")
    header,*rows=path.read_text().splitlines()
    terms,depth,span,order,parity,tested,negative=map(int,header.split())
    assert len(rows)<=negative<=tested and parity in (0,1)
    actual=orbit(terms)
    records=[]
    seen=set()
    for row in rows:
        index,count,prefix,suffix,replacement=row.split()
        index,count,prefix,suffix=map(int,(index,count,prefix,suffix))
        assert 0<=index<terms and 1<=count<=depth+1
        assert (prefix,suffix) not in seen
        seen.add((prefix,suffix))
        source=actual[index]
        a,b=edge_path(table,source),edge_path(table,replacement)
        assert source!=replacement and len(a)==len(b) and source[-1]==replacement[-1]
        assert order-1<=prefix and 0<=suffix and prefix+suffix<len(a)
        assert a[:prefix]==b[:prefix] and (not suffix or a[-suffix:]==b[-suffix:])
        assert table[a[-1]]==table[b[-1]]
        for k in range(1,order+1):
            assert factors(a,k,parity)==factors(b,k,parity)
        value=ordinary(replacement)
        end=value
        for _ in range(count):
            end=step(end)
        digits=str(end)
        assert digits==digits[::-1]
        records.append(dict(index=index,steps=count,prefix=prefix,suffix=suffix,
                            replacement=replacement,value=str(value),palindrome=digits))
    frontier=[record for record in records if not any(
        o["prefix"]>=record["prefix"] and o["suffix"]>=record["suffix"]
        and (o["prefix"],o["suffix"])!=(record["prefix"],record["suffix"]) for o in records)]
    return dict(level=level,terms=terms,depth=depth,span=span,order=order,
                parity=bool(parity),tested=tested,negative=negative,
                records=len(rows),frontier=frontier)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base",type=Path)
    parser.add_argument("reports",type=Path,nargs="+")
    args=parser.parse_args()
    print(json.dumps({report.stem:check(args.base,report) for report in args.reports},indent=2))
