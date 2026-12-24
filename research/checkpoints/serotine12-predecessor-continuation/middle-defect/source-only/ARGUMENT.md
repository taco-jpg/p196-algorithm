# Middle-defect predecessor transport — pending verification

This argument concerns the SAME physical LEFT20 cap and its accepted refined boundary/predecessor trace. The odd carry-clock premise remains explicit. The accepted nineteen-tail exclusion makes the predecessor present at every one of the 228 physical rows; phases separated by 76 are never identified.

At an even row with defect 6, strict bands force carry 0. The following odd row has defect 16 and carry 1. Its next edge has zero absorption gain because 16 differs from the positive-gain defect 14. If w is the original predecessor, i its actual prefix inlet, b the following actual prefix inlet, and v the intervening predecessor, the accepted retained-pair equations give

```
v = (6 + (w+i)/10)%10 + w%10
y = (16 + (v+b)/10)%10 + 16%10
z = (v+b)%10 + (v+16/10)%10.
```

The existing defect13 pin applies to this SAME output predecessor z. With w<=18 and i,b<=1, the complete necessary relation is SixStep in MiddleDefectScalar.lean.txt. The next defect is 12 or 13. No separate pin witness or independent carry normalization is introduced.

At an even row with defect 12, carry is 1. The next row has defect 2 and carry 0, so its following edge also has zero absorption gain. The exact equations are

```
v = (12 + (w+i)/10)%10 + (w+1)%10
y = (2 + (v+b)/10)%10 + 3%10
z = (v+b)%10 + (v+3/10)%10.
```

The existing defect5 pin applies to the same z. The next defect is 5 or 6, giving TwelveStep. Each scalar table has only 19*2*2=76 inputs; the draft uses kernel decision proofs, with no unverified native decision axiom. Actual compilation, official same-object replay and imported audits have not yet occurred. The physical consumer remains in preparation outside the verified build and outside the frozen five-target native gate.

## Surviving branches and failed shortcut

The scalar field loops `(6,previous1) <-> (12,previous16)` and `(6,previous2) <-> (12,previous17)` survive. They each lose two tail cells over four edges, offset by the four original movement flags. This prevents a conclusion that every middle-defect row is locally impossible. The phase5 local-control draft reaches defect6/previous2 at run17 while satisfying the original single-edge equations. It supplies neither a closed cap nor a projected-cycle converse.

The useful outstanding implication is global: combine this exact transport with physical positive-gain targets and the fixed movement schedule. All new statements here remain source-only. P196 is unresolved.
