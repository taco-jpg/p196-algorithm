# Head45 earlier-second argument

Status: independent source review passed; actual Lean compilation, replay and axiom audit remain pending.

Let Qs be the actual row at b+s, with b independently0,80,160. All suffix carries below are the actual highCarry for that row, not freely identified across times.

1. At original42, the accepted bulk head is4. For source prefix[4,A] and suffix carry c in {0,1}, the second output is A%10+(4+(A+c)/10)%10. The source bound A<=18 gives (A+c)/10<=1 and hence Q43[1]<=14.
2. At moving44 the accepted source head is3 and the assumed target head45 is9. Writing y=Q44[1] and d=H44(2), the equation is9=y%10+(3+(y+d)/10)%10. With y<=18,d<=1, this forces y=6 or15.
3. At stationary43, the accepted source head is11; the original low inlet is0. Write a=Q43[1],c=H43(2). The head equation is3=1+(11+(a+c)/10)%10, so (a+c)/10=1. The second equation is y=(a+1)%10+(a+c)%10. For y6 this forces a12,c1; y15 would force a17,c0, contrary to a<=14. Therefore Q43[1]=12,Q44[1]=6,H43(2)=1.

The accepted JointPhysical import supplies the original highCarry definition. The Lean wrapper obtains every partial edge from the accepted actual-cap projection, retains the original scalar inlet in highCarry, and uses the accepted original head theorem and width>=5 theorem. Only tiny closed known-port equalities use kernel decide. The inverse arithmetic uses omega; no enumeration of candidate words is introduced.

Deduplication checked the accepted generic OuterSecond API, the existing outer-second domain report, HeadDomains, PrefixWindowCaps, and current W20 issue dialogue. Those records do not supply this exact earlier-second implication; no claim of exhaustive repository text search is made. Existing accepted theorems are reused directly.

Significance: the remaining head9/B14 work can now share exact earlier second cells and an actual carry identity. This does not exclude the head9 branch, construct a240-row cap, capture the original196 orbit, or decide P196.

Actual source: [Head45EarlierSeconds](P196/W20ScalarT240/Head45EarlierSeconds.lean.txt). Registry: [preview](registry/W20Head45EarlierSeconds.json). Report: [candidate](W20Head45EarlierSeconds.md).
