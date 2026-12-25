# QNineCarryLocalControl R1: split the fixed diagram proof

The exact original compile log reports failure to synthesize Decidable at line 101 for the expanded fixed conjunction. It does not identify a particular instance-depth or resource limit.

The sole proof change first constructs the existing 16 TripleCell conjuncts explicitly. Each TripleCell is then unfolded and its three NGCell conjuncts are constructed explicitly. The unchanged NGCell definition is unfolded separately in each of the 48 resulting goals, and ordinary decide checks the same nine fixed numeral propositions in that goal. No custom instance, axiom, metaprogram, native_decide, recursion option, resource cap, or public premise is introduced.

All nine original theorem statements, including the three public endpoints, are byte-identical. The 16 supplied cell tuples, all carry correlations, the pointwise Q-nine theorem, and the separate SAME-growth predecessor obstruction remain unchanged. The complete full3 imported audit is identical.

This is a proof-structure repair only. The local diagram still has no assertion of global admissibility or actual196 realization. The original failed run remains accepted0; no object, replay, or audit success is inferred. New strict compilation and acceptance are pending independent source/controller review and the designated original gate.
