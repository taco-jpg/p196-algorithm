#!/usr/bin/env python3
"""Extract fixed walks from the preserved two-target inverse probe.

No predecessor census is run. Only the saved paths and the explicit new
eleven-edge connector are checked with the two-inlet forward-prefix map.
The resulting Lean certificate independently checks the same forward map.
"""
import argparse
import gzip
import json
from pathlib import Path

CONNECTOR = [
    [11,11,0,0], [5,15,9,9], [2,17,14,4], [1,8,17,1],
    [10,7,9,11], [9,17,1,9], [4,18,10,4], [2,9,5,2],
    [1,4,12,10], [10,3,9,1], [5,1,9,10], [2,10,14,4],
]

def forward(word, inlet):
    low, carry = [], 0
    for a in word:
        low.append((a + carry) % 10)
        carry = (a + carry) // 10
    high_reversed, carry = [], inlet
    for a in reversed(word):
        high_reversed.append((a + carry) % 10)
        carry = (a + carry) // 10
    high = list(reversed(high_reversed))
    if carry:
        high = [1] + high
    return [a + b for a, b in zip(low, high)]

def checked_pairs(words):
    pairs = []
    for target, source in zip(words, words[1:]):
        assert len(target) == len(source) == 4
        assert source[0] > 0 and all(0 <= x < 19 for x in source)
        choices = [e for e in range(2) if forward(source, e) == target]
        assert choices, (target, source)
        pairs.append([source, choices[0]])
    return pairs

def pack(pair):
    word, inlet = pair
    return 2 * sum(x * 19**i for i, x in enumerate(word)) + inlet

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-data", type=Path,
        default=Path(__file__).with_name("two_overflow_inverse_branches.json.gz"))
    parser.add_argument("--output", type=Path,
        default=Path(__file__).with_name("shared_four_cycle_witness.json"))
    args = parser.parse_args()
    if args.source_data.suffix == ".gz":
        data = json.loads(gzip.decompress(args.source_data.read_bytes()))
    else:
        data = json.loads(args.source_data.read_text())
    probes = data["probes"]
    assert [p["root"] for p in probes] == [[11,0,11,0],[11,0,11,11]]
    cycle = probes[0]["cycle"]
    assert cycle == probes[1]["cycle"]
    assert len(cycle) == 14 and cycle[0] == cycle[-1] == [1,7,5,15]
    entries = [p["entry_stack"][:p["entry_stack"].index(cycle[0])+1] for p in probes]
    assert len(entries[0]) == len(entries[1]) == 64
    assert entries[0][8:] == entries[1][8:]
    assert entries[0][41] == CONNECTOR[-1]
    parts = {
        "lead0": entries[0][:9],
        "lead1": entries[1][:9],
        "stem": entries[0][8:42],
        "tail": entries[0][41:],
        "lead2": CONNECTOR,
        "cycle": cycle,
    }
    result = {
        "status": "fixed-walk extraction; Lean verification pending",
        "source_pin": "03cf9b3",
        "source_data": "two_overflow_inverse_branches.json.gz",
        "relation": "SevenColumnProjection.forwardPrefix",
        "targets": [entries[0][0], entries[1][0], CONNECTOR[0]],
        "cycle_root": cycle[0],
        "cycle_length": 13,
        "entry_lengths": [63, 63, 33],
        "parts": {},
    }
    for name, words in parts.items():
        pairs = checked_pairs(words)
        result["parts"][name] = {"words": words, "pairs": pairs, "packed": list(map(pack, pairs))}
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"verified_fixed_edges": sum(len(v["pairs"]) for v in result["parts"].values()),
                      "entry_lengths": result["entry_lengths"], "cycle_length": 13,
                      "output": str(args.output)}))

if __name__ == "__main__":
    main()
