"""New scalar arithmetic controls, not a temporal/prefix search.

The equivalent body was executed once in a Python heredoc during source
preparation. This saved file preserves that exact calculation for recovery.
"""
from itertools import product
from pathlib import Path
import json


def f74(a, b, c, k):
    return (a % 10 + 5 + (a + (b + (c + k) // 10) // 10) // 10,
            (b + a // 10) % 10 + (a + (b + (c + k) // 10) // 10) % 10,
            (c + (b + a // 10) // 10) % 10 + (b + (c + k) // 10) % 10)


def f73(a, b, c, k):
    return ((a + 1) % 10 + (a + (b + (c + k) // 10) // 10) % 10,
            (b + (a + 1) // 10) % 10 + (b + (c + k) // 10) % 10,
            (c + (b + (a + 1) // 10) // 10) % 10 + (c + k) % 10)


def f72(a, b, c, k):
    return ((a + 1) % 10 + 8 + (a + (b + (c + k) // 10) // 10) // 10,
            (b + (a + 1) // 10) % 10 + (a + (b + (c + k) // 10) // 10) % 10,
            (c + (b + (a + 1) // 10) // 10) % 10 + (b + (c + k) // 10) % 10)


def main():
    r = {
        "scope": "New standalone scalar controls for hand-derived frame72/73/74 inverse identities only; no original temporal/prefix model rerun",
        "bounds": {"a": [0, 18], "b": [0, 18], "c": [0, 18], "k": [0, 1]},
        "f74_to_698": [], "f73_to_head_17_0": [],
        "f73_to_head_8_0": [], "f72_to_1080": [],
        "f72_to_10310": [], "f72_to_14139": [],
    }
    for a, b, c, k in product(range(19), range(19), range(19), range(2)):
        p = (a, b, c, k)
        if f74(*p) == (6, 9, 8):
            r["f74_to_698"].append(p)
        o = f73(*p)
        hg = (a + (b + (c + k) // 10) // 10) // 10 == 1
        if hg and o[0] in (1, 10) and o[1:] == (17, 0):
            r["f73_to_head_17_0"].append((p, o))
        if hg and o[0] in (1, 10) and o[1:] == (8, 0):
            r["f73_to_head_8_0"].append((p, o))
        o = f72(*p)
        if o == (10, 8, 0):
            r["f72_to_1080"].append(p)
        if o == (10, 3, 10):
            r["f72_to_10310"].append(p)
        if o == (14, 13, 9):
            r["f72_to_14139"].append(p)
    Path(__file__).with_name("scalar_controls.json").write_text(
        json.dumps(r, indent=2) + "\n")


if __name__ == "__main__":
    main()
