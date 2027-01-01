# Cofinal GF ancestry and exact prior-growth obstruction for paired marker defect

Exact root checked `paired_GF_ancestor.py` Git blob 0ce626d3463e164e45c8fc96db3b2a37aa186c80: Python3 exit0, PASS60 original literal rows, all independent 2-cell full-port loops. Worker hosted independent base75 rows. This supplies an exact earlier antecedent to the paired-marker localized repunit-defect source studied separately in the expanding-machine lane.

For arbitrary p,r>=0:
- true odd source raw `[11,5,2,2] (7,2)^p [9,11] (7,2)^r [16]`, center16;
- actual G yields true even `[2,7,7,4] 9^(2p) [12,1] 9^(2r+1) [14]`;
- actual F yields true even `[4,14,14] 9^(2p+1) [4,4] 9^(2r+2)`.
All three rows safe. The signed G shadow after initial cut is `[2,5,2,2](7,2)^p[-1,2](7,2)^r[7]`; true extra ordinary coefficient14 arises from center16 and terminal high carry1.

Exact root checked `paired_shadow_head_gate.py` blob c5e7e45c0c8519794ea0efa03ee31cea4ec1ba8f: PASS local inverse F stack / signed G shadow gate counts:
GF [1,1,2,1,2,1,0], GFF [1,0], GFFF [1,2,0].
This overapproximates every target G-shadow alias by allowing both raw representatives r,r+9 at strict target residues, with only forced true G head q0=11 retained. For p>=2, all previous GF/GFF/GFFF calendars fail already in the first few columns, regardless of all remaining body/terminal data. Direct G cannot yield q0=11. Flat predecessor heads of q0=11 are necessarily 5, then2, then1; another earlier F to positive head1 is impossible. Thus for p>=2 every actual same-G-shadow source alias has at most3 prior actual clocks. This is a root-ancestry obstruction, not a theorem of forward termination or Lychrel existence.

Both proofs use original folded carry/true center arithmetic and literal integers, with no changed map. The GF relation is finite and not recurrent.

Replay:
```
python3 paired_GF_ancestor.py
python3 paired_shadow_head_gate.py
```
