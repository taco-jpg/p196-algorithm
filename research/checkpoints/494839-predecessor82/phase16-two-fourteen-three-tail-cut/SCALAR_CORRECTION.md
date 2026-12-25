# Paired scalar carry correction

The first diagnostic found a counterexample to an overstrong intermediate statement: with incoming low carry1, incoming high carry0 and output3, the source coefficient1 has outgoing high carry0, not1. Exact counterexample `(s,c,z)=(1,0,3)`.

The corrected source retains the pair: `(z,s,c)=(3,1,0)` or `(12,5,1)`. The planned actual14 argument excludes the source-coefficient1 branch before using outgoing high carry1. No published Lean-verified theorem is changed. This corrects an unverified intermediate lemma and clarifies the dependency order in the preliminary tail argument.
