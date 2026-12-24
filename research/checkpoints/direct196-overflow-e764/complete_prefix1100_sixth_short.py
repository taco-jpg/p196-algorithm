#!/usr/bin/env python3
"""Complete the three saved finite1100 sixth-column branches at short widths.

The existing long inverse rows are loaded unchanged. This program enumerates
only the3969 admissible full words of widths1 through5, computes their exact
next full word, adds all incoming short predecessors, and reranks the resulting
finite dependency graph. It never queries the long inverse again.
"""
import argparse
import hashlib
import gzip
import itertools
import json
from pathlib import Path

TARGETS = [(11,11,0,0,0,11), (11,11,0,0,11,0), (11,11,0,0,11,11)]

def short_words():
    words = []
    for n in range(1,6):
        for half in itertools.product(range(19), repeat=(n+1)//2):
            if half[0] == 0:
                continue
            word = tuple(half[min(i,n-1-i)] for i in range(n))
            if n % 2 and word[n//2] % 2:
                continue
            words.append(word)
    assert len(words) == len(set(words)) == 3969
    return words

def next_word(word):
    digits, carry = [], 0
    for a in word:
        digits.append((a + carry) % 10)
        carry = (a + carry) // 10
    assert carry in (0,1)
    if carry:
        digits.append(carry)
    return tuple(a + b for a,b in zip(digits,reversed(digits)))

def word_code(word):
    code = 1
    for x in word:
        code = 19*code+x
    return code

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--saved-long-data", type=Path, required=True)
    parser.add_argument("--output", type=Path,
        default=Path(__file__).with_name("prefix1100_sixth_certificate.json"))
    args = parser.parse_args()
    stored = args.saved_long_data.read_bytes()
    raw = gzip.decompress(stored) if args.saved_long_data.suffix == ".gz" else stored
    data = json.loads(raw)
    chosen = [p for p in data["probes"] if tuple(p["root"]) in TARGETS]
    assert len(chosen) == 3
    assert [len(p['rows']) for p in chosen] == [86,1,7]
    long_rows = {}
    for p in chosen:
        assert p["status"] == "COMPUTED_ACYCLIC" and not p["capped"]
        for row in p["rows"]:
            w = tuple(row["word"])
            assert len(w) == 6
            prev = tuple(sorted(tuple(s) for s in row["predecessors"]))
            if w in long_rows:
                assert long_rows[w] == prev
            long_rows[w] = prev
    assert all(s in long_rows for prev in long_rows.values() for s in prev)
    short = short_words()
    short_outputs = {s: next_word(s) for s in short}
    nodes = set(long_rows)
    while True:
        added = {s for s,t in short_outputs.items() if t in nodes} - nodes
        if not added:
            break
        nodes.update(added)
    edges = {w:set(long_rows.get(w,())) for w in nodes}
    for s,t in short_outputs.items():
        if t in nodes:
            assert s in nodes
            edges[t].add(s)
    ranks, active = {}, set()
    def rank(w):
        if w in ranks:
            return ranks[w]
        assert w not in active, ("cycle after exact short closure",w)
        active.add(w)
        ranks[w] = max((rank(s)+1 for s in edges[w]),default=0)
        active.remove(w)
        return ranks[w]
    for w in nodes:
        rank(w)
    result = {
        "status": "COMPUTED_COMPLETE_WITH_SHORT_CROSSINGS; Lean pending",
        "saved_long_data_sha256": hashlib.sha256(raw).hexdigest(),
        "long_rows_reused": len(long_rows),
        "short_domain_size": len(short),
        "short_rows_added": len(nodes)-len(long_rows),
        "target_ranks": [{"target":t,"rank":ranks[t]} for t in TARGETS],
        "short_edges": [{"source":s,"target":t,"source_rank":ranks[s],"target_rank":ranks[t]}
                        for s,t in sorted(short_outputs.items()) if t in nodes],
        "rows": [{"word":w,"code":word_code(w),"rank":ranks[w],
                  "long_predecessors":long_rows.get(w,()),
                  "short_predecessors":sorted(s for s in edges[w] if len(s)<6)}
                 for w in sorted(nodes,key=word_code)],
    }
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:v for k,v in result.items() if k not in ("rows","short_edges")}))
    print(json.dumps({"short_edges":result["short_edges"]}))

if __name__ == "__main__":
    main()
