# SAME future obstruction: q18=10, q19=9, q20=18

This is a private source-only helper. Its interface is the current f8bd `future_one_three_nine_impossible` interface with only the lemma name and four scalar hypotheses changed. All predecessor histories remain explicit. The same q has width L; B, C and D have width L+1. The assumptions already supplied by the current public frame suffice; the helper adds no public premise.

At q column20, the reflected carry is floor((18+qback21)/10)=1. Column19 then gives qback19=1, while the ordinary recurrence gives qlow20=1. The growing emission produces B19=1 and B20=9, and Blow20=0.

Let b be carry B((L+1)-21). Admissibility gives b=0 or1, and Bback20=floor((9+b)/10)=b. If b=0, the nongrowing B row gives C19=3, Clow20=0 and C20=18. The next nongrowing row has D20=8+(18+Cback21)%10, which is16 or17 because Cback21≤1. This contradicts D20≤9.

If b=1, the same row gives C19=4, Clow20=0 and C20=9. Then D19=5+(4+Cback20)%10=9+Cback20. Its bound forces Cback20=0. The reflected recurrence at C20 forces Cback21=0. Consequently D20=9+9=18, again a contradiction.

Every reflected q index uses L; every reflected B/C index uses L+1. Concrete row-equality types normalize 19/20/21 indices before arithmetic tactics. Local B/C aliases are normalized explicitly before admissibility and row use. The proof uses only the existing row helpers, core rewriting, case splitting and omega; it contains no by_contra tactic, axiom, sorry, native_decide, provider action or model enumeration.

Uniform owns the disjoint incoming/scalar argument which would derive q20=18 from the remaining support row. This packet does not change the frozen f8bd source or claim the public tuple has already been excluded. No Lean execution or native acceptance is claimed.
