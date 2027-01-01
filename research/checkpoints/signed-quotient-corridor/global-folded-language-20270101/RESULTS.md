# Exact replay receipt (non-Lean)

Published code blob SHA values match the local tested source bytes:
- quotient_language.cpp b17744ea1af7d09c1fe9d696eaa3744caf3b5ce2
- regular_image.py 5088111a260bf9666ef0b15e25631c51beb17bd2
- verify_language.py b1f37ebba00bcdc6731c2e6dac5c49a932f931c4
- multi_stock.py c614b1f76f8a265b88de134958148b04670d7d4f
- pump_certificate.py 55dd9f0576a223f0da766f87e609d7c894ff0a31

Completed run:
    L0 135 states shortest 190
    L1 raw 11120 minimized 1949 shortest 290
    L2 raw 98948 minimized 33302 shortest 690
    L3 cap 500000; incomplete, no emptiness/equivalence claim
Here "shortest" means a BFS folded-word witness, not the least numeric quotient.

Larger cap 2000000:
    raw 1509945 max subset 10 total subset entries 5741766
    minimization timed out (no minimized L3 count, no fixed-point claim).

Independent validation:
    L 0 cases 109999 accepted 92622 disagreements 0
    L 1 cases 109999 accepted 34662 disagreements 0
    L 2 cases 109999 accepted 17709 disagreements 0

Exact regular-image checks:
    99 (1269)^r 12680, both r>=6 parities: all families satisfy L1 at t=0,...,18; first failing L1 inclusion at t=19.
    476 (0726)^r 0722, both r>=6 parities: first failing L1 inclusion at t=13.
    1 (8010)^r 8064: t=1.
    1 3^r 4449: t=4.
    90 0^r 684219: t=0.
No return inclusion was found.

Two-stock exact comparison:
    first multi sample 98118811881189126912691269126912681188118811880
    first single sample 99126912691269126912691269126912691269126912680
    0 states 26 26 multi<=single False single<=multi False multi safe True single safe True
    1 states 26 26 multi<=single True single<=multi True multi safe True single safe True
    EXACT LANGUAGE COALESCENCE AT 1

Direct pumping certificate for K_r=99 (1269)^r 12680:
For both r=6 and r=7, i=11, period4, every row is an exact full carry-state loop and returns in target L0. The final two Boolean fields of the state are always (seen charge=true, first=false). State columns below are (lp,hp,cl,ct,bl,bh,actual growth,pending). Pair symbols are 10*low+high.

t | source tile | target tile | returning state
0 | 21,12,96,69 | 33,33,66,66 | 6,9,1,1,0,0,0,0
1 | 33,33,66,66 | 77,77,22,22 | 6,6,1,0,1,-1,0,0
2 | 77,77,22,22 | 44,44,55,55 | 2,2,0,1,-1,1,0,0
3 | 44,44,55,55 | 90,99,9,0 | 5,5,1,0,1,-1,1,0
4 | 90,99,9,0 | 9,99,90,0 | 0,0,0,0,0,0,0,0
5 | 9,99,90,0 | 90,77,9,22 | 0,0,1,1,-1,1,0,0
6 | 90,77,9,22 | 90,55,9,44 | 2,2,0,0,0,0,0,0
7 | 90,55,9,44 | 98,10,1,89 | 4,4,0,0,0,0,1,8
8 | 98,10,1,89 | 77,22,22,77 | 8,9,0,1,0,0,0,0
9 | 77,22,22,77 | 44,54,55,45 | 7,7,0,1,0,0,1,4
10 | 44,54,55,45 | 88,9,11,90 | 4,5,1,0,0,0,0,0
11 | 88,9,11,90 | 70,7,29,92 | 9,0,1,0,0,0,1,0
12 | 70,7,29,92 | 88,88,11,11 | 9,2,1,0,1,-1,0,0
13 | 88,88,11,11 | 66,66,33,33 | 1,1,0,1,-1,1,0,0
14 | 66,66,33,33 | 27,22,72,77 | 3,3,0,1,-1,1,1,7
15 | 27,22,72,77 | 90,44,9,55 | 7,7,1,1,0,0,0,0
16 | 90,44,9,55 | 0,0,0,0 | 5,5,0,0,1,0,1,0
17 | 0,0,0,0 | 0,0,0,0 | 0,0,0,0,0,0,0,0
18 | 0,0,0,0 | 0,0,0,0 | 0,0,0,0,0,0,1,0

Base r=6 time19 quotient 120094121330000000000000000012313049102.
Base r=7 time19 quotient 1200941213300000000000000000000012313049102.
Inserting one extra loop adds eight zeros at time19. Direct cap addition gives time20 palindrome for the entire two-parity family. No infinite trajectory claim.

The full mathematical adapter and terminal conditions are in README.md. The test code is not a Lean proof; Lean 4.19 was not installed in this run environment. No formal acceptance, no all-time seed, no claim of exhaustion of all regular candidate languages.
