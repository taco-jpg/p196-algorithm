# Neutral band outside base 10: base-6 control and the open bases 3, 5, 7, 14

## Base 6 (positive control, LEAN-VERIFIED)
T. B. Hughes (2026, https://mathdiscoveries.org/results/lychrel-base-6-families) gave base-6 families with
T^12 x(m) = x(m+3).  They are neutral-band certificates in this repository's format: `python3 hughes6.py` checks the
families with big integers (m = 0..11) and finds, with the repository mirror, a 12-edge cycle accepted by `cycleOK 6`:
exterior period 4 (|B| 4..6), streams e1 = gam = (01)^6, centre of 97..101 coefficients, trim pattern v = 000000101010.
`python3 hughes6.py --lean` regenerates `lean/P196/Nondecimal/Base6/NeutralCycle/Base6.lean` byte for byte (`exists_lychrel6`,
standard axioms).  Lesson for the decimal search: the centre needs **6 periods of the stream** (P = 12) and width 98;
the decimal centre searches with 1-3 laps would not have seen such a centre (the all-period edge relaxation would).

Controls of the decimal tools on this certificate:
- exterior census `../structure/bauto 6 1 8 -w`: finds the stream (p = 4, g = 1010, e = 1010, B_t = rotations of Hughes's exteriors).
- exact centre automaton `../structure/cauto_fast 6 010101010101 010101010101 98 98 -v 000000101010`: FEASIBLE m0 = 98 (18 s).
- all-period edge relaxation, base-generic port `kink6b.cpp` (only change to `kink6.cpp`: the base is read from $BASE; on
  the decimal control `wire_ctrl.tbl` it prints exactly the decimal numbers): accepting states keep growing,
  31, 99, 328, 909, 2479, 6574, 18829 (K = 3..9), never a false exclusion.

## Open bases: neutral exteriors and the all-period relaxation (COMPUTED)
`g++ -O2 -o kink6b kink6b.cpp; ./relax.sh b g e Kmax` (streams from `bauto b 1 12`).  Accepting states of Cyc(K):
| base | g | e | K = 3, 4, 5, ... |
|---|---|---|---|
| 3 | 11100 | 01010 | 33 70 39 **0** (K = 6) |
| 3 | 11100 | 01011 | 11 33 79 164 386 824 1959 3937 8287 18369 (K <= 12, alive) |
| 3 | 11101100 | 10100101 | 40 91 217 ... 117310 (K <= 12, alive) |
| 3 | 1110011100 | 0101001010 | 66 140 78 **0** |
| 5 | 10100100 | 01100101 (and its complement) | 101 200 339 96 251 437 776 1251 1832 3967 (alive) |
| 7 | 100 | 010 | 2 **0** |
| 7 | 100100 | 011011 | 84 160 432 ... 313512 (alive) |
| 7 | 100100100 | 010011011 | 124 **0** |
| 7 | 100101011000 | 011011001001 | 189 561 ... 1238227 (K = 11, alive) |
| 14 | 10 | 10 | 54 15 1 **0** |
| 14 | 1010010100 | 0101110100 (and 1010001011) | 186 172 178 332 260 526 (K <= 8, alive) |
(Decimal, for contrast: every census stream dies at K = 6, `results/bands/uniform/neutral-band-no-cap-all-periods.md`.)
A 0 closes that stream for every centre width and period; "alive" decides nothing.
Exact centre searches so far (`cauto_fast b e^k g^k 1 1 -vall -allm -sym -cap 20000000`, <= 5 GB):
base 7 (100100, 011011) k = 1, 2: no centre of any width; base 3 (11100, 01011) k = 2: no centre of any width;
base 7 k = 3: every pattern capped (NOPERIOD at 20 M states); base 3 (11101100, ...) and base 5 k = 2: out of memory.
These need the large machine, with k up to the multiple that makes Sigma gam even and P <= 32 (Hughes needed 6 laps).
Not claimed: a Lychrel number in base 3, 5, 7 or 14; anything about base 10 or 196.
