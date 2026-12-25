# Failed closure of the reduced nine-port invariant

Status: source-only; independent review and native verification pending. No search, transition-state census, compiler, payload read, or accepted-proof replay was performed.

The proposed induction retained Rj=Qj=9, lowRj=0, and upperR(j+1)=upperQ(j+1)=1 on the SAME V->R->Q growing/nongrowing history. The initial eighth-coordinate argument uses the stronger predecessor fact V6=13, giving R7<=13. At the next step, the actual equation permits V7=5 or14. The former only bounds R8 by15; the latter only bounds it by14. Thus the essential <=13 bound is not invariant.

The witness is one analytically prescribed symmetric word V of width18:
[12,18,0,18,9,9,13,5,9,9,5,13,9,9,18,0,18,12].
The source defines this one word literally, proves its admissibility with closed Fin18 checks, and uses a closed decide proof for the exact two actual iterPairs rows. This is a new pending Lean certificate, not a recorded native success or a seed census.

Its actual growth yields width19 and R prefix[3,12,9,9,9,0,4,9,14]; the next actual nongrowing row has width19 and Q prefix[7,4,9,9,9,1,9,9,9]. The full public type binds all necessary low/high cuts to carry on these actual row functions. At j=7, R7=Q7=9, lowR7=0, and upperR8=upperQ8=1. Yet R8=14, while Q8=9 and even the next upperR9/upperQ9 remain1. The V7=5 branch is explicit: lowV8=0, upperV8=upperV9=0, V8=9, so R8=9+5=14.

This is a countercondition to closure from the reduced V/R/Q invariant. It does not supply the earlier P->S->V portion of the six-ancestor caller, a canonical orbit196 occurrence, global firstness, or the retained future terminal history. It therefore does not realize the remaining actual branch. A valid global induction needs a stronger invariant using earlier P/S/E constraints or an independent forward-terminal necessity. The already paired exact Q7=9 source remains unchanged.

Only literal word length, boundedness, symmetry, exact source/audit types, fixed scope, and remote byte identities were checked by the author. The carried-row equations are stated in the full pending Lean certificate, with no external finite-state enumeration.
