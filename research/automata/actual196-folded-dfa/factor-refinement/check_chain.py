"""Independently replay exact factor-observer equalities and reverse-and-add."""
import argparse
import json
from pathlib import Path

from check_exchange import factors
from suffix_search import edge_path, fold, ordinary, projection, step
from window_bound import orbit


def replay(table, record):
    assert record["status"]=="REFUTED"
    t,d=record["index"],record["steps"]
    assert 0<=t<record["terms"] and 1<=d<=record["depth"]+1
    rows=[]
    current=orbit(t+1)[t]
    prefix,suffix=record["prefix"],record["suffix"]
    parity=record["parity"]
    for word in record["path"]:
        a,b=edge_path(table,current),edge_path(table,word)
        assert len(a)==len(b) and current[-1]==word[-1]
        assert table[a[-1]]==table[b[-1]]
        assert a[:prefix]==b[:prefix] and (not suffix or a[-suffix:]==b[-suffix:])
        same_prefix=next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),len(a))
        same_suffix=next((i for i,(x,y) in enumerate(zip(reversed(a),reversed(b))) if x!=y),len(a))
        for k in range(1,record["order"]+1):
            assert factors(a,k,parity)==factors(b,k,parity)
        phased=factors(a,2,True)==factors(b,2,True)
        value=ordinary(word)
        after=step(value)
        rows.append(dict(source=current,substitute=word,ordinary=str(value),successor=str(after),
                         prefix=same_prefix,suffix=same_suffix,same_phased_2grams=phased))
        current=fold(after)
    assert rows and sum(row["source"]!=row["substitute"] for row in rows)
    terminal=int(rows[-1]["ordinary"])
    for _ in range(d):
        terminal=step(terminal)
    assert str(terminal)==str(terminal)[::-1]
    return dict(index=t,minimum_prefix=min(r["prefix"] for r in rows),
                minimum_suffix=min(r["suffix"] for r in rows),
                phases_match=all(r["same_phased_2grams"] for r in rows),
                palindrome=str(terminal),rows=rows)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("table",type=Path)
    p.add_argument("report",type=Path)
    a=p.parse_args()
    print(json.dumps(replay(projection(a.table),json.loads(a.report.read_text())),indent=2))
