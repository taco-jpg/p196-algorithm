# Asynchronous nested-stock contact, 2027-01-01

No Lychrel existence proof. Distinct contact ordering test based on the nested independent timer at 5f6a530a2880ea9b1a6bc16c4232ec08734e496c and the affine-contact README blob fafe89772e93786b77f7faf94142b621755fdbbe. The 53-cell P,W words are taken from its first phase; repeat P 9^u W 18^v rev(W) 9^y comp(W) 0^z independently 2,3,4 times before a true center zero. Deliberately shorten either the first internal zero separator or the first 18 reserve while other reserves remain long, with skewed durations. This is a finite exact scan, not an exclusion of arbitrary nested contacts. Original reverse-and-add computed by full symmetric coefficient RLE, carry zero, true final carry, then reflected sum zipper; palindrome tested on actual normalized decimal digit RLE. A run's outgoing carry stabilizes immediately; merging equal adjacent runs is exact. Initial nonpalindromicity and physical step consistency independently tested via literal BigInt reverse-add. Search signature retains every short and non-stock run exactly; only 0,9,18 runs of length >=4 are variable. A same-signature componentwise nondecreasing length pair would be a candidate for symbolic affine verification, not a proof. A contact statistic merely means fewer marked runs at a 24-clock sample, not a certified physical collision of a particular wall. One stored earlier signature per seed; therefore absence of hits is not even a complete exclusion of all pairs in a finite trace.

Run `node contact.js`.

Executed result:
```json
{
  "checks": 480,
  "result": {
    "count": 144,
    "trans": 34560,
    "pals": 0,
    "hits": [],
    "maxRuns": 33,
    "initialRuns": 31,
    "firstContact": {
      "24": 90,
      "96": 39,
      "120": 6,
      "144": 9
    },
    "maxLongAfter": 33,
    "examples": [
      {
        "copies": 2,
        "mode": 0,
        "contact": 144,
        "finalLong": 4
      },
      {
        "copies": 2,
        "mode": 1,
        "contact": 96,
        "finalLong": 4
      },
      {
        "copies": 3,
        "mode": 0,
        "contact": 96,
        "finalLong": 8
      },
      {
        "copies": 3,
        "mode": 1,
        "contact": 96,
        "finalLong": 8
      },
      {
        "copies": 4,
        "mode": 0,
        "contact": 96,
        "finalLong": 12
      },
      {
        "copies": 4,
        "mode": 1,
        "contact": 96,
        "finalLong": 12
      }
    ]
  }
}
```

Remaining gap: construct a genuine nondepleting variable-time role exchange, or a different physical exterior with all-time true-center closure. No Lean verification performed. Neither closed P53 T24 graph nor width<=6 cap enumeration repeated. Serotine registration rejected at capacity; no agent stopped.
