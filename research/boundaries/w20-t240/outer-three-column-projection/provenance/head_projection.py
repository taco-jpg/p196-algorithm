#!/usr/bin/env python3
"""Exact necessary W20/mask1000 outer-head projection. COMPUTED, not Lean-verified."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DATA = json.loads((ROOT / "phase_data.json").read_text())
W, SCALAR = DATA["leftRows"], DATA["scalarRows"]

def norm(xs, carry):
    ds = []
    for x in xs:
        v = x + carry
        ds.append(v % 10)
        carry = v // 10
    return ds, carry

def cut(t, offset=0):
    return (t + 3) // 4 + offset

def low(t, j):
    w = W[t % 8]
    return norm(w[:j % 20], norm(w + w, 0)[1])[1]

def high(t, j):
    w = W[t % 8]
    return norm(w[j % 20:][::-1], norm(w[::-1] * 2, 0)[1])[1]

def high_digit(t, j):
    return (W[t % 8][j % 20] + high(t, j + 1)) % 10

def ports(t, offset=0):
    j = cut(t, offset)
    return dict(cut=j % 20, low=low(t, j), high=high(t, j),
                preceding=high_digit(t, j + 19), bulk=W[t % 8][j % 20],
                target=W[((t + 1) % 240) % 8][j % 20],
                clock=1-t % 2, advance=int(t % 4 == 0),
                scalar=SCALAR[t % 6], scalar_carry=int(SCALAR[t % 6] >= 10))

def moving(t, offset=0):
    assert t % 4 == 0
    p = ports(t, offset)
    return [dict(x=x, c=c) for x in range(19) for c in range(2)
            if (x+c)//10 == p["high"]
            and (x+p["low"]) % 10+p["preceding"] == p["target"]]

def edges(t, offset=0):
    assert t % 4 != 0
    p, out = ports(t, offset), []
    for x in range(19):
        for c in range(2):
            if (x+c)//10 != p["high"]:
                continue
            y = (x+p["low"]) % 10 + ((x+c) % 10 if p["clock"] == 0 else p["preceding"])
            if y <= 18:
                out.append(dict(x=x, c=c, y=y))
    return out

def result(offset=0):
    blocks, domains = [], {}
    for t in range(0, 80, 4):
        target = sorted({e["x"] for e in moving(t+4, offset)})
        ds, kept = {t+4: target}, {}
        for s in range(t+3, t, -1):
            kept[s] = [e for e in edges(s, offset) if e["y"] in target]
            target = sorted({e["x"] for e in kept[s]})
            ds[s] = target
        ds[t] = sorted({e["x"] for e in moving(t, offset)})
        blocks.append(dict(start=t, moving=moving(t, offset), domains=ds, edges=kept,
                           bulk=[ports(t+i, offset)["bulk"] for i in range(5)]))
        domains.update({s: xs for s, xs in ds.items() if s < 80})
    exceptions = {s: xs for s, xs in domains.items()
                  if xs != [ports(s, offset)["bulk"]]}
    return dict(status="COMPUTED_NOT_LEAN_VERIFIED", offset=offset,
                scope="Necessary local four-edge projection, unknown240 rows independent.",
                domains=domains, exceptions=exceptions, blocks=blocks, source=DATA["source"])

if __name__ == "__main__":
    r = result()
    assert r["exceptions"] == {25:[6,8],26:[12,17],27:[9,14],45:[4,9]}
    assert all(all(e["x"] == ports(t)["bulk"] for e in moving(t)) for t in range(0,80,4))
    (ROOT / "head_projection.json").write_text(json.dumps(r, indent=2, sort_keys=True)+"\n")
    print(json.dumps(dict(status=r["status"], exceptions=r["exceptions"])))

