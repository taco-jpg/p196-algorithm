# Fifth Core: proof decomposition after the observed OOM

The original source1cfe produced exit1 after273.463235 seconds, an empty stdout, no axiom reports and no object. Its exact stderr was INTERNAL PANIC: out of memory followed by one LF. The diagnostic identifies no declaration or tactic location. This repair does not claim a measured failing line.

Only the final arithmetic proof block changes. All three public declaration types, the complete FifthProfile definition, the complete Run consumer, both audit selectors, imports and options stay exact. Execution limits remain1200 seconds and6 GiB; no successor invocation has occurred here.

The original proof formed a seven-way coefficient split and four binary splits, then asked omega to prove a six-way disjunctive profile in every branch. The new proof first derives the linear relations b+19=2*a+h and d+19=2*c+l from the exact normalization equations. The quotient equalities (a+1)/10=1 and (c+1)/10=1 are explicit. The lower bounds a>=10 and c>=10 follow from the existing input and admissible d conditions.

The seven possible a values are then handled separately. For a=10,11,12,13 the b/10 quotient is explicitly0 and v=0; for a=15,16 it is1 and v=1. Each surviving branch constructs its designated Or alternative directly. The a=14 branch splits only h, obtains b=9 or10, and contradicts either the admissible d range or c>=10. The a=16 branch derives d=5,h=l=0. This removes the product of four independent bit splits and the large disjunctive solver target without changing the theorem.

The source/API/inverse comparison checks all exact owned and called declaration spans. It is a source review, not a Lean acceptance claim. The previous source, process result, empty stdout, stderr, original API and first observer's LF mismatch are retained. Runtime retains sole successor invocation ownership after Root's independent boundary.
