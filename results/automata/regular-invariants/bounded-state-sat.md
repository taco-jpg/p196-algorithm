# RegularInvariantSAT
**COMPUTED** (exact SAT, CaDiCaL 1.5.3), format soundness PAPER PROOF as in AgentN04FoldedRegularInvariant / N09FoldedRationalInvariant.
Search over *all* DFA invariants (closed under the folded reverse-and-add transducer, palindrome-safe, nonempty) up to a
state bound. These bounds apply to invariants represented by such a DFA. **Scope correction:** a template with synchronized
unbounded counters can have a nonregular exact language, as explained in
[the synchronized-counter report](../../../reports/periodic/two-band-pumping/counter-synchronized-six-cycle.md). No blanket reduction of every counter
format to a DFA is claimed; a safe regular invariant covering a particular family would need its own proof.
- base 2: no certificate DFA with <= 6 states + sink; a 7-state one exists and is the classical orbit of 22 (found automatically;
  independent product check, transducer-free integer test, 3000-step big-integer replay).
- base 10: no certificate DFA with <= 4 states + sink. base 3 (also open): none with <= 5 states + sink (`python3 cegis.py 3 1 5`).
- The transducer agrees with big-integer reverse-and-add on 2,330,602 integers in 17 bases.
Calibration: the template languages of the known certificates have roughly 25 (base 26), 170 (base 11) and several hundred
states (bases 9, 17) [estimate, not minimal sizes]; the direct search does not reach that (base 3: k = 10 direct SAT 12 min and
k = 12 CEGIS about 30 min unfinished), so this is a sound general synthesizer/checker, not a decimal certificate. Not claimed: any bound beyond the stated k; anything about 196.
Code: `calculation/automata/folded-invariant-synthesis/` (README.md; `python3 test_folded.py`, `python3 synth.py 10 4`, `python3 cegis.py 2 1 7`,
`python3 check.py models/cegis_b2_k7.json 16`).
