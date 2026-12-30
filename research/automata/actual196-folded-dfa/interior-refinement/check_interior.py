"""Verify the arithmetic and observer equalities in each interior substitution."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "monitor-refinement"))
from window_bound import orbit
from suffix_search import edge_path, ordinary, projection, step


def check(base, path):
    level = int(path.stem[-1])
    q = projection(base / f"filter{level}.dfa")
    header, *records = path.read_text().splitlines()
    terms, depth, span, operation, tested, joined, negative = header.split()
    terms, depth, span, tested, joined, negative = map(int,(terms,depth,span,tested,joined,negative))
    assert len(records) <= negative <= joined <= tested
    actual = orbit(terms)
    rows = []
    keys = set()
    for row in records:
        t, d, p, s, parity, word = row.split()
        t,d,p,s,parity = map(int,(t,d,p,s,parity))
        original = actual[t]
        a,b = edge_path(q,original),edge_path(q,word)
        assert 0<=t<terms and 1<=d<=depth+1 and 1<=p<len(a) and 0<=s<=len(a)-p
        assert (p,s,parity) not in keys
        keys.add((p,s,parity))
        assert original != word and original[-1]==word[-1] and len(a)==len(b)
        assert a[:p]==b[:p] and (not s or a[-s:]==b[-s:])
        assert q[a[-1]]==q[b[-1]]
        assert Counter(original)==Counter(word)
        assert bool(parity)==(Counter(original[:-1:2])==Counter(word[:-1:2]))
        if operation=="loop":
            assert Counter(a)==Counter(b)
        even_edges = Counter(a[::2])==Counter(b[::2]) and Counter(a)==Counter(b)
        value = ordinary(word)
        palindrome = value
        for _ in range(d):
            palindrome = step(palindrome)
        digits = str(palindrome)
        assert digits==digits[::-1]
        rows.append(dict(t=t,steps=d,prefix=p,suffix=s,parity=bool(parity),word=word,
                         ordinary=str(value),palindrome=digits,edge_parity=even_edges))
    # Keep the maximal verified prefix/suffix rectangles for each observer.
    frontiers={}
    for label,selected in (("pair_histogram",rows),
        ("parity_pair_histogram",[r for r in rows if r["parity"]]),
        ("parity_edge_histogram",[r for r in rows if r["edge_parity"]])):
        frontiers[label]=[r for r in selected if not any(
            o["prefix"]>=r["prefix"] and o["suffix"]>=r["suffix"] and
            (o["prefix"],o["suffix"])!=(r["prefix"],r["suffix"]) for o in selected)]
    return dict(level=level,operation=operation,terms=terms,depth=depth,span=span,tested=tested,
                joined=joined,negative=negative,records=len(rows),frontiers=frontiers)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("base",type=Path)
    p.add_argument("reports",type=Path,nargs="+")
    args=p.parse_args()
    print(json.dumps({f.stem:check(args.base,f) for f in args.reports},indent=2))
