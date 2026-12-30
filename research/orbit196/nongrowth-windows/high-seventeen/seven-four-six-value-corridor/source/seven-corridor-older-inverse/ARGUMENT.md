# SAME six-value corridor: older K=7

Status: SOURCE_ONLY_UNCOMPILED. P196 remains UNDECIDED; no actual196 occurrence or global closure.

Theorem: SevenCorridorOlderInverse.four_nongrowing_six_value_corridor_inverse (full23). Four SAME nongrowing maps K->J->C->B->F at index i<N, admissible K/J/C/B of width N, lower carries1011 and reflected carries0110, together with F in[3,5] or[12,14], force K=7. The exact output includes J in{15,16}, C in{10,12}, B in{1,2,5,6}, outgoing lower0110, J=15+nextBackK, nextBackJ=0, C+20=2J, B+19=2C+nextBackC, F=2B+1+nextBackB.

Proof decomposition: the B map and zero current reflectedB imply B+nextBackB<=9. Its lower carry equation and F range force nextLowB=0 and the four B values. The C map/current reflectedC1 then force nextLowC1 and C10/12. The J map/current reflectedJ1 forces nextLowJ1,nextBackJ0,J15/16. Finally the K map/current reflectedK0 forces K7,nextLowK0 and its exact reflected relation. Each step is a separate four-natural scalar lemma proved by omega. The public proof uses only exact physical balance equations, column constraints, four scalar applications and explicit conjunction projections.

The retained correlations reduce to:
F3: J15,C10,B1,nextBackK0,nextBackC0,nextBackB0.
F4: J15,C10,B1,nextBackK0,nextBackC0,nextBackB1.
F5: J15,C10,B2,nextBackK0,nextBackC1,nextBackB0.
F12: J16,C12,B5,nextBackK1,nextBackC0,nextBackB1.
F13: J16,C12,B6,nextBackK1,nextBackC1,nextBackB0.
F14: J16,C12,B6,nextBackK1,nextBackC1,nextBackB1.

No palindrome guard, growing M premise, following reflectedM value, or new width premise is introduced. Existing GrowingMatchedOffset.physical_matched_growing_offset/full14 already supplies the needed M3/12 continuation once this K7 result is attached. It will be reused rather than reproved; its exact native status is being reconciled through365.

Author102 checks/40 projections and424 exact integer checks/4 implications/416 negated clauses passed. The arithmetic engine establishes these source formulas only; it does not replace Lean compilation. Source/audit corrections0, native calls0. Four physical helpers are literal from baebf67fd1ffeb4af679109341523654e4fd6817. Full original inputs and exact reproduction are retained.
