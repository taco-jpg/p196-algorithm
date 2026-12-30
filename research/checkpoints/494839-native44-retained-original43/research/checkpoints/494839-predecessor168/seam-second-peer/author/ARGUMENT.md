# Actual second coefficient at the physical seam

Authored Lean, not compiled. The parent closing-carry source75a0888a709a7a14eb573954524f83b8d961c81d is source-peer closed and pending compilation.

Let x be the actual phase79 second coefficient, y its successor's second coefficient, c the source suffix carry after two coefficients, and d the successor's head inward carry. For width>=2, the existing SecondData supplier and closing-carry result give x,y<=18, c,d<=1 and

```text
1 = (x+c)/10,
y = x%10 + (x+c)%10,
11 = (y+1)%10 + (17+d)%10.
```

If d=0, y is3 or13; if d=1, y is2 or12. The first two equations then force (x=11 and y=2+c) or (x=16 and y=12+c), together with c+d=1. The generic arithmetic proof retains all four variables; it evaluates no prefix graph.

Both physical edges use the same middle row. Base160 is239->0->1, with actual modular successors. The three fixed exterior port cases are evaluated without identifying unknown rows or actual carries across laps. No fixed-width23 mask, phase53 membership, incoming-preimage premise, or80-periodic unknown-row assumption is introduced.

With one additional retained cell, this supplies the phase79 terminal guard [8,11] or [8,16] for the proposed fourth-column refinement. It does not retroactively remove any head-only witness, assert cap existence, or rerun the complete stronger79 census.

Public endpoints: W20ScalarT240.Terminal79Second.closing_second_arithmetic, caps_phase79_second_trace, caps_phase79_second_value. Each has an axiom-print command. No source/Lean invocation occurred.
