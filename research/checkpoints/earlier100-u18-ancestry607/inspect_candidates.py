#!/usr/bin/env python3
"""Exact full-row diagnostic using the unchanged published inverse enumerator.

This is computational evidence only. A returned chain is also checked by
ordinary integer reversal/addition; no completeness theorem is asserted here.
"""
from pathlib import Path
import hashlib, importlib.util, json, time

ROOT = Path(__file__).resolve().parent
PROVIDER = ROOT / "providers/full_inverse.py"
spec = importlib.util.spec_from_file_location("full_inverse", PROVIDER)
inv = importlib.util.module_from_spec(spec)
spec.loader.exec_module(inv)

def pairword(n):
    ds = tuple(map(int, str(n)[::-1]))
    return tuple(a+b for a,b in zip(ds, reversed(ds)))

def realize(w):
    assert inv.valid(w)
    ds = [0]*len(w)
    for i in range(len(w)//2):
        ds[i] = max(0, w[i]-9)
        ds[len(w)-1-i] = w[i]-ds[i]
    if len(w)%2:
        ds[len(w)//2] = w[len(w)//2]//2
    n = sum(x*10**i for i,x in enumerate(ds))
    assert n>0 and len(str(n))==len(w) and pairword(n)==w
    return n

def numeric_step(n):
    return n + int(str(n)[::-1])

def inspect(w, depth=8):
    started = time.monotonic()
    layers = [{w}]
    children = {}
    reports = []
    for d in range(depth+1):
        current = layers[-1]
        reports.append({"depth":d, "count":len(current),
                        "widths":sorted({len(v) for v in current}),
                        "rows":[list(v) for v in sorted(current)]})
        if not current or d==depth:
            break
        nxt = set()
        for target in sorted(current):
            for parent in sorted(inv.pred(target)):
                assert inv.valid(parent) and inv.step(parent)==target
                nxt.add(parent)
                children[(d+1,parent)] = target
        if len(nxt)>200000:
            raise RuntimeError("new diagnostic layer exceeds 200000")
        layers.append(nxt)
    witnesses = []
    if len(layers)==depth+1:
        for ancestor in sorted(layers[-1]):
            rows = [ancestor]
            for d in range(depth,0,-1):
                rows.append(children[(d,rows[-1])])
            n = realize(ancestor)
            values = [n]
            for _ in range(depth+7):
                values.append(numeric_step(values[-1]))
            assert [pairword(v) for v in values[:depth+1]]==rows
            assert pairword(values[depth])==w
            pal = [i for i,v in enumerate(values) if str(v)==str(v)[::-1]]
            witnesses.append({"ancestor":n, "values":values, "rows":rows,
                              "palindrome_times":pal,
                              "target_time":depth,
                              "target_value":values[depth],
                              "growth":[len(str(b))-len(str(a)) for a,b in zip(values,values[1:])]})
            if len(witnesses)==20:
                break
    return {"target":list(w),"layers":reports,"witnesses":witnesses,
            "elapsed_seconds":time.monotonic()-started}

def main():
    examples = json.loads((ROOT.parent/"phase100100599/physical_examples.json").read_text())["examples"]
    data = {"status":"COMPUTATIONAL_ONLY_NOT_A_LEAN_THEOREM",
            "provider_git_blob":"8f17a9d3ce6fef13b61b1f6601a337288b80f8fe",
            "provider_local_sha256":hashlib.sha256(PROVIDER.read_bytes()).hexdigest(),
            "search_depth":8,"cases":[]}
    for case in examples:
        result = inspect(tuple(case["pair_rows"][0]))
        result["original_representative"] = case["seed"]
        data["cases"].append(result)
        (ROOT/"five_candidates.json").write_text(json.dumps(data,indent=2)+"\n")
        print(json.dumps({"representative":case["seed"],
                          "counts":[r["count"] for r in result["layers"]],
                          "witness_count":len(result["witnesses"]),
                          "elapsed_seconds":result["elapsed_seconds"]}), flush=True)

if __name__=="__main__":
    main()
