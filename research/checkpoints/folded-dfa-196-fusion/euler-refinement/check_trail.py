"""Independently replay the projected profile and the decimal arithmetic."""
import argparse
from collections import Counter
import json
from pathlib import Path

from trails import orbit, ordinary, projection, edge_path, fold, step


def profile(tokens, order, phase):
    return Counter((i%phase,tuple(tokens[i-order+1:i+1])) for i in range(order-1,len(tokens)))


def replay(table, record):
    assert record["result"]=="REFUTED"
    index,steps=record["index"],record["steps"]
    assert 0<=index<record["terms"] and 1<=steps<=record["depth"]+1
    current=orbit(index+1)[index]
    rows=[]
    for alias in record["path"]:
        a,b=edge_path(table,current),edge_path(table,alias)
        assert len(a)==len(b) and current[-1]==alias[-1] and table[a[-1]]==table[b[-1]]
        p,s=record["prefix"],record["suffix"]
        assert a[:p]==b[:p] and (not s or a[-s:]==b[-s:])
        k,m=record["order"],record["phase"]
        for order in range(1,k+1):
            assert profile(a,order,m)==profile(b,order,m)
        lead=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),len(a))
        tail=next((i for i,(x,y) in enumerate(zip(reversed(a),reversed(b))) if x!=y),len(a))
        n=ordinary(alias)
        successor=step(n)
        rows.append(dict(source=current,substitute=alias,ordinary=str(n),successor=str(successor),
                         prefix=lead,suffix=tail))
        current=fold(successor)
    end=int(rows[-1]["ordinary"])
    for _ in range(steps):
        end=step(end)
    palindrome=str(end)
    assert palindrome==palindrome[::-1] and palindrome==record["palindrome"]
    assert any(row["source"]!=row["substitute"] for row in rows)
    return dict(index=index,steps=steps,minimum_prefix=min(r["prefix"] for r in rows),
                minimum_suffix=min(r["suffix"] for r in rows),palindrome=palindrome,rows=rows)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("table",type=Path)
    p.add_argument("report",type=Path)
    a=p.parse_args()
    print(json.dumps(replay(projection(a.table),json.loads(a.report.read_text())),indent=2))
