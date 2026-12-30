#!/usr/bin/env python3
"""Bounded exact full-row U18 ancestry search; computational evidence only."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import hashlib, json, time
from inspect_candidates import inv, numeric_step, pairword, realize, ROOT

@lru_cache(maxsize=200000)
def predecessors(w):
    ps = tuple(sorted(inv.pred(w)))
    assert all(inv.valid(p) and inv.step(p)==w for p in ps)
    return ps

@lru_cache(maxsize=200000)
def ancestors(w, depth):
    if depth==0:
        return (w,)
    for p in predecessors(w):
        path = ancestors(p, depth-1)
        if path:
            return path+(w,)
    return ()

def numeric_history(path):
    vals=[realize(path[0])]
    for _ in range(len(path)-1+7):
        vals.append(numeric_step(vals[-1]))
    assert tuple(pairword(n) for n in vals[:len(path)])==path
    return {"values":vals,"rows":[list(w) for w in path],
            "palindrome_times":[i for i,n in enumerate(vals) if str(n)==str(n)[::-1]],
            "growth":[len(str(b))-len(str(a)) for a,b in zip(vals,vals[1:])]}

def future(w):
    vals=[realize(w)]
    for _ in range(7):
        vals.append(numeric_step(vals[-1]))
    rows=[pairword(n) for n in vals]
    growth=[len(str(b))-len(str(a)) for a,b in zip(vals,vals[1:])]
    pal=[i for i,n in enumerate(vals) if str(n)==str(n)[::-1]]
    if growth[:6]!=[1,0,0,1,0,0] or rows[3][:2]!=(11,9):
        return None
    if any(x>9 for x in rows[6]) or pal!=[7]:
        return None
    return {"representative":vals[0],"numbers":vals,"growth":growth,
            "pair_rows":[list(r) for r in rows]}

def main():
    start=time.monotonic()
    report={"status":"COMPUTATIONAL_ONLY_NOT_A_LEAN_THEOREM",
            "provider_git_blob":"8f17a9d3ce6fef13b61b1f6601a337288b80f8fe",
            "enumeration":"half=[11,7,18]+tail; tail entries0..18; no center or an even center0..18",
            "depth":8,"complete_tail_lengths":[],"cases":[],"witnesses":[],"tested":0}
    for k in range(4):
        kstart=time.monotonic();count=0
        for tail in product(range(19),repeat=k):
            half=(11,7,18)+tail
            for center in [()]+[(x,) for x in range(0,19,2)]:
                w=half+center+half[::-1]
                report["tested"]+=1
                f=future(w)
                if f is None:
                    continue
                count+=1
                path=ancestors(w,8)
                first_empty=None
                if not path:
                    for depth in range(1,9):
                        if not ancestors(w,depth):
                            first_empty=depth;break
                entry={"word":list(w),"representative":f["representative"],
                       "first_empty_ancestor_depth":first_empty}
                if path:
                    history=numeric_history(path)
                    assert history["rows"][-1]==list(w)
                    entry["history"]=history
                    report["witnesses"].append(entry)
                report["cases"].append(entry)
                if path:
                    report["stopped_on_witness"]=True
                    report["elapsed_seconds"]=time.monotonic()-start
                    (ROOT/"short_tail_ancestry.json").write_text(json.dumps(report,indent=2)+"\n")
                    print(json.dumps({"found":entry,"tested":report["tested"],
                                      "elapsed_seconds":report["elapsed_seconds"]}),flush=True)
                    return
        report["complete_tail_lengths"].append(k)
        report["elapsed_seconds"]=time.monotonic()-start
        report["cache_info"]={"predecessors":list(predecessors.cache_info()),
                              "ancestors":list(ancestors.cache_info())}
        (ROOT/"short_tail_ancestry.json").write_text(json.dumps(report,indent=2)+"\n")
        print(json.dumps({"completed_tail_length":k,"tested":report["tested"],
                          "seven_hit_words_at_length":count,
                          "total_seven_hit_words":len(report["cases"]),
                          "elapsed_seconds":time.monotonic()-kstart}),flush=True)

if __name__=="__main__":
    main()
