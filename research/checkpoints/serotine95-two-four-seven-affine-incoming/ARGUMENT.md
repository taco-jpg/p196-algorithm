# TwoFourSeven actual incoming cover

Status: SOURCE_ONLY / NATIVE_PENDING. Original196 remains UNDECIDED.

## Exact statement

The sole complete statement and all thirteen callers are in API_BINDINGS.json. At actual time k>0, let the canonical folded row of width W>=4 begin [2,4+3b,5+10(1-b)+v], where b,v are bits. The proof returns one actual canonical predecessor a at time k-1, its admissibility and width L>=4, the exact nextWidth equality, and every next-column equality. All branch conclusions concern this same a,L.

## Width boundary and actual witness

At width4, reflection identifies target columns1 and2. Their prescribed values would require 4+3b=5+10(1-b)+v, impossible for binary b,v. Thus W>=5 is derived internally. The accepted actual_predecessor utility then obtains the canonical a,L and all output joins; no external predecessor or extra witness premise is introduced.

## Nongrowing branch

The first three exact folded no-overflow cell equations give predecessor prefix [1,2+b,7+5b+v], lower carries [0,0,0,b], and reflected carries [0,0,b,1-v]. The new second and third scalar lemmas retain both bit values before the actual-orbit restriction is used.

Apply the already accepted Actual196OuterOneGlobal.actual196_outer_one_tail at time k-1 to this same canonical predecessor with first column1. Its positive-second-column upper bound gives 7+5b+v<=2+b+9. Hence 4b+v<=4, and the binary bounds yield b+v<=1. Only the nongrowing b=v=1 case is removed. This step is an application of an existing global orbit theorem, not a new proof of that theorem. Nongrowth gives L=W.

## Growing branch

The growing outer equation fixes predecessor head11 and lower carry1=1. Write z,h,r for the actual reflected carries at L-1,L-2,L-3. The second emission and back transition force p1=2+3b+9z and lower carry2=z. If b=0, the next emission is at most12, whereas the target third column is15+v; this arm is impossible. Thus b=1 and p1=5+9z.

The third emission and back transition give p2=v+9h, lower carry3=h, h<=v+z, and h<=v+r. These two inequalities retain the wrap requirements on both ends. In particular v=0,h=1 requires z=r=1; the x=9 corner is not discarded. The result returns prefix [11,5+9z,v+9h], lower carries [0,1,z,h], reflected carries [1,z,h,r], and L+1=W.

## Proof and evidence status

Four new scalar lemmas, two local profile compositions, and the complete actual-row theorem are saved in the paired Lean source. The imported audit reproduces the whole public type and applies all thirteen callers, then prints axioms. Eleven exact private utility bodies are credited in REUSE_AND_DEPENDENCIES.json.

The saved diagnostic examines only the new scalar implications:1220 assignments,30 antecedents,0 counterexamples. It was executed once and is not Lean acceptance. The author source checker verifies exact source/audit hashes, full type/application, actual Global call, literal donor reuse, and source-readback bindings;61 checks pass. Genuine independent source review and native compile/replay/imported type-and-axiom verification remain pending.

No first-palindrome witness, physical realization, orbit occurrence, or global P196 exclusion follows from this necessary incoming cover. No old proof or predicate census was rerun. Native errors: none observed because this new module has not yet been attempted.
