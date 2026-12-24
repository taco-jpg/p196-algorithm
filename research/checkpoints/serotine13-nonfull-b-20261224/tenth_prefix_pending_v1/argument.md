# Tenth original predecessor: pending Lean source

Status: SOURCE ONLY. No native compilation or kernel replay has yet checked
the two new modules. P196 remains unresolved.

The accepted complete original inverse gives exactly

```
pred2 [10,3,9] = [[5,1,9],[5,1,14],[9,13,5],[9,13,14]]
pred2 [10,12,18] = [[5,6,9]]
```

All five source prefixes occur in the existing W3 invariant with rank0.
Thus that guard cannot exclude any of them. These are two fixed inverse
queries using the existing functions, not a new graph census or a claim
that any source belongs to the orbit of196.

For an admissible reflected source beginning with5, its high reflected
carry is at most1, so the final carry is `(5+b)/10=0`. For a source
beginning with9 whose image begins with10, zero final carry would emit
`9+(9+b)%10`, which is18 or9 for `b=0` or`b=1`. Neither is10. The actual
final carry is therefore1. This binds the prefix alternatives to the
same source's genuine carries.

Applying the pending actual ninth-history theorem at the SAME original
time gives a canonical row at`t-9` of width`2*m+6`. Its canonical ordinary
predecessor at`t-10` has the complete successor-column join. The new source
classification then gives either width`2*m+6`, carry0, and one of the three
head5 prefixes; or width`2*m+5`, carry1, and one of the two head9 prefixes.
The theorem retains both canonical rows and the entire original join.

Dependencies: BDeltaOneNinthProfiles is accepted at6c01490. The existing
BDeltaOneNinthClock remains in the separate four-consumer verification
gate; this new consumer cannot be accepted before that dependency passes.
The new profile module can be checked independently using the accepted
NinthProfiles object. No accepted proof should be recompiled or replayed.
