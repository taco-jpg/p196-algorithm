#!/usr/bin/env python3
"""Full-row safe incoming control, with11-divisibility and actual phase checks."""
from functools import lru_cache
from itertools import product
import json,time
from search_short_tails import predecessors, future
from inspect_candidates import numeric_step,pairword,realize,ROOT

@lru_cache(maxsize=200000)
def realize11(w):
    L=len(w);half=L//2
    mid=(w[half]//2)*10**half if L%2 else 0
    states={(mid%11,False):()}
    for i in range(half):
        nxt={}
        for (res,asymmetric),digits in states.items():
            for low in range(max(0,w[i]-9),min(9,w[i])+1):
                high=w[i]-low
                if i==0 and high==0:
                    continue
                value=low*10**i+high*10**(L-1-i)
                key=((res+value)%11,asymmetric or low!=high)
                nxt.setdefault(key,digits+(low,))
        states=nxt
    if (0,True) not in states:
        return None
    n=mid
    for i,low in enumerate(states[(0,True)]):
        n+=low*10**i+(w[i]-low)*10**(L-1-i)
    assert n%11==0 and str(n)!=str(n)[::-1] and pairword(n)==w
    return n

@lru_cache(maxsize=200000)
def safe11_ancestors(w,depth):
    if depth==0:
        return (w,) if realize11(w) is not None else ()
    for p in predecessors(w):
        child=numeric_step(realize(p))
        if child%11 or str(child)==str(child)[::-1]:
            continue
        path=safe11_ancestors(p,depth-1)
        if path:
            return path+(w,)
    return ()

actual=[196]
for _ in range(100):
    actual.append(numeric_step(actual[-1]))

def history(path):
    values=[realize11(path[0])]
    for _ in range(len(path)-1+7):
        values.append(numeric_step(values[-1]))
    assert tuple(pairword(n) for n in values[:len(path)])==path
    pal=[i for i,n in enumerate(values) if str(n)==str(n)[::-1]]
    assert pal==[15] and all(n%11==0 for n in values)
    widths=[len(str(n)) for n in values]
    offsets=[a for a in range(8,60)
             if all(values[i]%99==actual[a+i]%99 and
                    a+i+11<=4*widths[i] and 2*widths[i]<=a+i+7
                    for i in range(16))]
    return {"values":values,"rows":[list(w) for w in path],
            "widths":widths,"palindrome_times":pal,"actual_matching_offsets":offsets,
            "growth":[len(str(b))-len(str(a)) for a,b in zip(values,values[1:])]}

def main():
    start=time.monotonic()
    report={"status":"COMPUTATIONAL_ONLY_NOT_A_LEAN_THEOREM",
            "provider_git_blob":"8f17a9d3ce6fef13b61b1f6601a337288b80f8fe",
            "enumeration":"half=[11,7,18]+tail; tail entries0..18; no center or an even center0..18",
            "depth":8,"complete_tail_lengths":[],"cases":[],"witnesses":[],"tested":0,
            "additional_filter":"all16 numbers11-divisible, only palindrome at15, some global actual196 offset matching mod99 and both width bounds"}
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
                path=safe11_ancestors(w,8)
                first_empty=None
                if not path:
                    for depth in range(1,9):
                        if not safe11_ancestors(w,depth):
                            first_empty=depth;break
                entry={"word":list(w),"representative":f["representative"],
                       "first_empty_safe11_ancestor_depth":first_empty}
                if path:
                    h=history(path);entry["history"]=h
                    if h["actual_matching_offsets"]:
                        report["witnesses"].append(entry)
                report["cases"].append(entry)
                if report["witnesses"]:
                    report["stopped_on_witness"]=True
                    report["elapsed_seconds"]=time.monotonic()-start
                    (ROOT/"short_tail_safe11_ancestry.json").write_text(json.dumps(report,indent=2)+"\n")
                    print(json.dumps({"found":entry,"tested":report["tested"],
                                      "elapsed_seconds":report["elapsed_seconds"]}),flush=True)
                    return
        report["complete_tail_lengths"].append(k)
        report["elapsed_seconds"]=time.monotonic()-start
        report["cache_info"]={"predecessors":list(predecessors.cache_info()),
                              "safe11_ancestors":list(safe11_ancestors.cache_info()),
                              "realize11":list(realize11.cache_info())}
        (ROOT/"short_tail_safe11_ancestry.json").write_text(json.dumps(report,indent=2)+"\n")
        print(json.dumps({"completed_tail_length":k,"tested":report["tested"],
                          "seven_hit_words_at_length":count,
                          "total_seven_hit_words":len(report["cases"]),
                          "elapsed_seconds":time.monotonic()-kstart}),flush=True)

if __name__=="__main__":
    main()
