"""Search Euler substitutions that also fix all last symbol positions."""
import argparse
from functools import partial
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"euler-refinement"))
from check_trail import replay
from trails import edge_path, projection, search, trails


def last_positions(tokens, alphabet):
    return {(token if alphabet=="edge" else token%19):i for i,token in enumerate(tokens)}


def neighbors(table,word,order,phase,prefix,suffix,count,recipe,alphabet):
    edges=edge_path(table,word)
    end=len(edges)-suffix
    fixed=last_positions(edges,alphabet)
    anchors=sorted({prefix-1,end}|{i for i in fixed.values() if prefix<=i<end})
    intervals=[(a+1,b) for a,b in zip(anchors,anchors[1:]) if b-a>=3]
    choices=[]
    for start,stop in intervals:
        alternatives=list(trails(table,word,order,phase,start,len(edges)-stop,count,recipe))
        if alternatives:
            choices.append((start,stop,alternatives))
            yield from alternatives
    # Separate intervals can be composed because each retains its boundary context.
    if len(choices)>1:
        for _ in range(count):
            result=list(word)
            for start,stop,alternatives in choices:
                result[start:stop]=recipe.choice(alternatives)[start:stop]
            yield "".join(result)


def check(table, record):
    witness=replay(table,record)
    for row in witness["rows"]:
        left=edge_path(table,row["source"])
        right=edge_path(table,row["substitute"])
        assert last_positions(left,record["alphabet"])==last_positions(right,record["alphabet"])
    return witness


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("table",type=Path)
    p.add_argument("alphabet",choices=("letter","edge"))
    for field in ("terms","depth","order","phase","prefix","suffix","count","seed","cap","width","walk"):
        p.add_argument(field,type=int)
    p.add_argument("--dive",type=int,default=0)
    a=p.parse_args()
    assert a.phase>=1 and a.order>=2 and a.prefix>=a.order-1 and a.walk in (0,1)
    table=projection(a.table)
    result=search(table,a.terms,a.depth,a.order,a.phase,a.prefix,a.suffix,a.count,a.seed,
                  a.cap,a.width,a.walk,a.dive,partial(neighbors,alphabet=a.alphabet))
    result["alphabet"]=a.alphabet
    if result["result"]=="REFUTED":
        check(table,result)
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
