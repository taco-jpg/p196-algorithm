# SAT synthesis of regular (DFA) invariants for reverse-and-add

Format (soundness: PAPER PROOF, as in `results/automata/regular-centres/folded-regular-invariant.md`, `results/automata/regular-invariants/folded-rational-transducer.md`):
a DFA A over folded pair words (outer pair first; end letter `E` for even length, `C_v` for an odd centre 2v) is a
certificate if (closure) every valid w in L(A) has F(w) = fold(T(n)) in L(A), (safety) T(n) is never a palindrome for
valid w in L(A), (nonempty) L(A) has a valid word.  Then T(n0) is a base-b Lychrel number for any n0 with fold(n0) in L(A).
Every template certificate (neutral band, lattice, moving wall, nested band, counters) is such a language, so a search over
all k-state DFAs covers all of them at once, for DFAs that small.

Files
- `folded.py`: exact transducer F (any base), with the exact palindrome flag of T(n).
  `python3 test_folded.py` checks it against big-integer reverse-and-add in 17 bases (2,330,602 integers, 0 mismatches).
- `synth.py b k`: direct SAT encoding (closure and safety as inductive product sets, BFS levels for nonemptiness,
  BFS-canonical symmetry breaking, rejecting sink implicit); UNSAT at k = no certificate with exactly k states + sink.
- `cegis.py b k1 k2 [seconds]`: same problem, closure added lazily from exact counterexamples (faster for UNSAT).
- `check.py model.json [len]`: independent exact product check, transducer-free integer test, big-integer replay.

Results (COMPUTED, CaDiCaL 1.5.3 via PySAT)
- base 2: no certificate with <= 6 states + sink; a 7-state one exists (`models/cegis_b2_k7.json`, `python3 check.py
  models/cegis_b2_k7.json 16` -> CERTIFICATE_OK, smallest seed 35 = T(22), replay 3000 steps).  Its language is
  {1 0 1^j 2 C0, 1 0 1^j 2 1 E, 1 0 1^j 2 1 C1, 2 1^(j+1) 0 E, 2 1^(j+1) 0 C1}: the classical orbit of 22, found automatically.
- base 10: no certificate with <= 4 states + sink (`python3 synth.py 10 4`, 49 s for k = 4).
- base 3: no certificate with <= 5 states + sink (`python3 cegis.py 3 1 5`, 91 s for k = 5).
- Scaling: base 3 k = 10 (direct, 12 min) and k = 12 (CEGIS, about 30 min) and base 4 k >= 6 did not finish.  The template
  languages of known certificates are far larger (estimate: base 26 about 25 states, base 11 about 170, base 9 lattice and
  base 17 several hundred), so this is a sound general tool and a calibration, not a route to a decimal certificate by itself.
Not claimed: any decimal or base-3 certificate, anything about 196, any bound beyond the stated k.
