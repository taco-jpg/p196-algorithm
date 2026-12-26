# Four/eleven-thirteen affine incoming cover

The actual target prefix is [4,11+2b,5+5b+3c,1+15(1-c)+2e], with b,c,e in {0,1}. It is the necessary next predecessor family produced by NineTwoSevenAffine source9dde. This source proves a conditional actual-row cover directly from Foundation; it does not assume that any target row occurs.

For nongrowth, the four exact folded-cell equations force [2,5+b,12+3b+(2-b)c,e+(1-c)(17-10b)+10bc]. With chi=(1-b)(1-c)+bc, the complete cuts are low[0,0,0,1,chi] and high[0,0,1,chi,1-c]. All eight original bit arms remain.

For growth, the head is13. The second-column equation separates b=0 and b=1. When b=0, the third equation forces c=1 and the predecessor is [13,7+9z,1+9f,2e+9g]. The low/reflected cuts are [0,1,z,f,g] and[1,z,f,g,h], all four actual bits bounded. The fourth equation gives g<=e+f and e=0,g=1 implies h=1. No f<=z condition is valid: the two original scalar counterexamples with x=10,z=0,f=1 are retained in LOCAL_SCALAR_RESULT.json. They require the independent f arm, including the scalar prefix[13,7,10,9]. No physical realization is inferred from this scalar example.

When b=1, the combined third and fourth equations force c=e=1 and the sole predecessor prefix[13,18,13,9], with low[0,1,1,1,1] and high[1,1,1,0,0].

The public theorem obtains one actual canonical predecessor at k-1. It preserves Admissible, L>=4, the complete next-column equality and exact nextWidth. Nongrowth keeps L=W; growth keeps L+1=W. Its assumptions are k>0 and W>=5. These cannot be silently dropped when composing successive predecessors.

Nine private declarations are copied verbatim from accepted FourSeventeen corrected sourcead037; they receive no new mathematical credit. Eight new scalar implications feed two profiles and one actual endpoint. The full imported audit repeats the exact raw2171-byte type and all16 original arguments. Independent source/API review, strict Lean4.19 compilation, same-object replay and complete imported axiom audit remain pending. P196 is UNDECIDED.
