# Private lastRun total helper

Status: SOURCE_ONLY_UNCOMPILED. This fragment is for direct insertion after the existing private lastRun definition in Direct196Overflow.BOddGapElevenInverseExactCount. It is not an additional public module or admission target.

The proof defines flipCounts(a,b,c,d)=(d,c,b,a). The existing advance_nine_counts formula shows that this permutation commutes with the nine transition, using only commutativity of two natural-number sums. Induction transports the permutation through the existing run definition. Since flipCounts(initial) is the last-coordinate basis vector, lastRun m equals flipCounts(nineRun m). Reordering the four-coordinate sum then gives exactly the existing nineRun_total result.

The final private theorem is valid for every natural m and has no extra hypothesis:

```lean
private theorem lastRun_total (m : Nat) :
    (lastRun m).a + (lastRun m).b + (lastRun m).c + (lastRun m).d =
      fib (m+1)
```

The fragment contains only private definitions and lemmas. The review-context file supplies the requested imports, namespace, opens, unchanged lastRun definition, and a same-file private type assertion. It must not be imported as a way to access another file's private declaration; the intended integration is literal insertion of the fragment.

Exact called source interfaces and source pins are retained in source_api.json. The 11 author checks inspect text and interface bindings only. No finite path, fiber census, provider proof, native compiler, fixture, original endpoint, Git/network, or ref action was executed. The signed phase recurrence and complete fiber count statement remain root's separate work.
