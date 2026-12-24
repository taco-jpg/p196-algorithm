# Independent source 和 type review

Status: SOURCE_REVIEW_ONLY. Native verification remains pending.

The original d518c27541db5d57c1803e34abea09a5e47bdff0 packet was reviewed
as two complete Lean sources with three original imported full types.
The frozen Std-compatible source is
[b0bd90c91e4c5e31e814e5740acdafec43237c4f](https://github.com/taco-jpg/p196-algorithm/tree/b0bd90c91e4c5e31e814e5740acdafec43237c4f/research/checkpoints/serotine92-zero-seven-fourth).

## Scalar 和 physical binding

The third scalar tuple retains ThirdData 7 15 10 1 0 0 with output seven
和 concludes (x,y,v,hn,kn,jn)=(10,1,3,1,0,0).
The fourth retains ThirdData 10 1 3 1 0 0 with output zero
和 concludes (9,0,0,1,0,0).

The physical source derives the second-column coordinates from the same
literal U,T,R,Q history. Its actual third-column data gives U2=10,T2=1,R2=3
和 reflected carries at L-3 equal (1,0,0). It independently derives the
low carries at index two as (0,1,1), then at index three as (1,0,0).
These match the exact fourth-column ThirdData instantiation. The next
reflected carries at L-4 remain (1,0,0).

The actual growth output has coefficients S0=2,S1=2,S2=7. All four profile
states p,q,r,s belong to that same output 和 use the actual zero start state.
The fourth edge supplies a necessary outgoing mask 和 forces Q3=0.
The future carry Q(L-4) is kept separate from the past U/T/R carry states.
No independent mask-to-whole-word realizability assumption is introduced.

The width-three 和 width-four reflection overlaps are retained. Their
forced equalities U0=U2 和 U0=U3 contradict the established coefficients,
giving the public width bound L>=5.

The full canonical 0001000 history, Q0=11,Q1=0,Q2=7, 和 seventh-step
palindrome remain explicit. The public conclusion is U-prefix (1,7,10,9),
Q3=0, 和 actual reflected carries (1,0,0). Both scalar audits 和 the
physical audit match these three complete public statements.

## Bounded Std compatibility addendum

Root's actual Trace27 compiler diagnostic established that by_contra was
unavailable in this Std-only environment. The b0bd descendant replaces
exactly three scalar inequality blocks 和 two physical width blocks with
by_cases hgood, immediately returns the positive case, 和 retains the
original arithmetic contradiction in the negative case.

All three complete theorem headers were independently compared byte for
byte against d518 和 remain unchanged. Both original audits are unchanged:
scalar blob 516f62070ccdf3b49901eb6ac42319d5ad247dde 和 physical
blob 2c4949248f6786ca18cd87eef1cad7cbc4b877dd.
The frozen source blobs are 22fefbf80f1a14b650ef4604bc17ab1fb9dafc1b
和 77fc111bace582d0610880d85d06627ae23a71a3.
No unsupported by_contra invocation remains in either source.

No further concrete source/API or type defect was found. This review is
not a native acceptance claim. No ZeroThirdProjection import, fifth-column
contradiction, leaf exclusion, or P196 verdict appears in the new sources.
The rejected fifth high000 calculation is preserved as FAILED_BINDING;
the corrected high100 exploration remains computational evidence only.
