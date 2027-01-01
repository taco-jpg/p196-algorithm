# P53 left-wire front-speed lower bound (computational certificate)

Scope: known P53 left Opp9 wire and true GFFF clock, with a first non-nine coefficient present at each step. The front cannot move left. Unknown suffixes are conservatively overapproximated; shifts at least three are represented by a hub with cost three. The triple graph has 39,000 vertices and 131,587 edges. Its integer potential D in [-17,0] satisfies D(next) <= D(old) + 8*shift - 1 on every physical-step edge, and auxiliary hub edges have cost zero.

This yields average displacement at least 1/8 per clock for a periodic translating collar under these assumptions, equal to the GFFF center speed. It excludes a strictly slower intermediate waveform in a nondepleting periodic chain for this known exterior, **not arbitrary nonperiodic solutions or all decimal seeds**. The implication to original semantics requires the stated front abstraction; the graph inequalities are exact computational checks, not a Lean kernel theorem.

Reproduce with Python 3:
```sh
python3 -c 'import json; exec(json.load(open("rank.json"))["verify"])'
```
Independent root replay: exact Git blob 95fd966e009a7e612e0d4d74bd6f8b4a53452081 matched. Output:
```
graph 39000 131587 [38779, 28476, 25326, 18]
EXACT all weighted inequalities PASS 39000 -17 0
```
No actual Lychrel existence proof is claimed.
