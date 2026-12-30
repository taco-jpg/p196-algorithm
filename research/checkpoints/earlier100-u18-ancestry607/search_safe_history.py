#!/usr/bin/env python3
"""Exact bounded U18 inverse search additionally forbidding earlier palindromes."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import json,time
from search_short_tails import predecessors, future, numeric_history
from inspect_candidates import numeric_step, realize, ROOT

def palindrome(n):
    return str(n)==str(n)[::-1]

@lru_cache(maxsize=200000)
def safe_ancestors(w,depth):
    if depth==0:
        return () if palindrome(realize(w)) else (w,)
    for p in predecessors(w):
        if palindrome(numeric_step(realize(p))):
            continue
        path=safe_ancestors(p,depth-1)
        if path:
            return path+(w,)
    return ()

def main():
    start=time.monotonic()
    report={"status":"COMPUTATIONAL_ONLY_NOT_A_LEAN_THEOREM",
            "provider_git_blob":"8f17a9d3ce6fef13b61b1f6601a337288b80f8fe",
            "enumeration":"half=[11,7,18]+tail; tail entries0..18; no center or an even center0..18",
            "depth":8,"complete_tail_lengths":[],"cases":[],"witnesses":[],"tested":0,
            "additional_filter":"earliest realized seed and every later number before target+7 nonpalindromic"}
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
                path=safe_ancestors(w,8)
                first_empty=None
                if not path:
                    for depth in range(1,9):
                        if not safe_ancestors(w,depth):
                            first_empty=depth;break
                entry={"word":list(w),"representative":f["representative"],
                       "first_empty_safe_ancestor_depth":first_empty}
                if path:
                    history=numeric_history(path)
                    assert history["palindrome_times"]==[15],history
                    entry["history"]=history
                    report["witnesses"].append(entry)
                report["cases"].append(entry)
                if path:
                    report["stopped_on_witness"]=True
                    report["elapsed_seconds"]=time.monotonic()-start
                    (ROOT/"short_tail_safe_ancestry.json").write_text(json.dumps(report,indent=2)+"\n")
                    print(json.dumps({"found":entry,"tested":report["tested"],
                                      "elapsed_seconds":report["elapsed_seconds"]}),flush=True)
                    return
        report["complete_tail_lengths"].append(k)
        report["elapsed_seconds"]=time.monotonic()-start
        report["cache_info"]={"predecessors":list(predecessors.cache_info()),
                              "safe_ancestors":list(safe_ancestors.cache_info())}
        (ROOT/"short_tail_safe_ancestry.json").write_text(json.dumps(report,indent=2)+"\n")
        print(json.dumps({"completed_tail_length":k,"tested":report["tested"],
                          "seven_hit_words_at_length":count,
                          "total_seven_hit_words":len(report["cases"]),
                          "elapsed_seconds":time.monotonic()-kstart}),flush=True)

if __name__=="__main__":
    main()
