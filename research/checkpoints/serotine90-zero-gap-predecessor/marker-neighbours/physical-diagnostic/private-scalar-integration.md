# Proof-only source-neighbour factorization for Physical3660

Status: uncompiled candidate repair after the actual 300-second physical build timeout. The lower-heartbeat diagnostic remains authoritative about the cost location. Native/ref executions: 0. New mathematical credit: 0.

Original source: `366031983250997c46c23b040af3ae364b2e8e24`.
Private helper block: `9cbaeaaefa8d0b73089fca7165e05a64172325dd` (3,005 UTF-8 bytes; 79 lines).

The block belongs inside the existing namespace, before `physical_neighbour_data`. It introduces four private helpers only. Original imports, public theorem statements, public audits, physical histories, 和 global resource settings remain unchanged.

## Scalar inputs

`x,A,G,E,r,v` are exactly:
```lean
(q j) (q (j+1)) (g (j+1)) (e (j+1))
(carry q (L-(j+2))) (carry g (W-(j+2)))
```

The existing hypotheses `h47,hA,hrb,hvb` supply `x=4 or x=7`, `A<=18`, 和 the two carry-bit bounds. The only required growth equations are:
```lean
G+10*(A/10) = A+x+(A+r)/10
E+10*((G+1)/10) = G+x+1+(G+v)/10
```

A separate four-variable `Nat.mod_add_div` cancellation lemma converts these to:
```lean
G = A%10+x+(A+r)/10
E = (G+1)%10+x+(G+v)/10
```

Two closed `Fin 19 × Fin 2 × Fin 2` tables establish the already-stated bounds/pullbacks. Each table uses ordinary `decide` with theorem-scoped `synthInstance.maxSize 4096`; the physical theorem context never enters their proofs.

## Early integration

Replace only the original hElower/hEupper proof region, immediately after hcb, with:
```lean
  have sourceG : g (j+1)+10*(q (j+1)/10) =
      q (j+1)+q j+(q (j+1)+carry q (L-(j+2)))/10 := by
    simpa only [qlo2, qback1] using eqG
  have sourceE : e (j+1)+10*((g (j+1)+1)/10) =
      g (j+1)+q j+1+(g (j+1)+carry g (W-(j+2)))/10 := by
    simpa only [glo2, gback1] using eqE
  have sourceScalar := source_neighbour_scalar
    (q j) (q (j+1)) (g (j+1)) (e (j+1))
    (carry q (L-(j+2))) (carry g (W-(j+2)))
    h47 hA hrb hvb sourceG sourceE
  have hElower : q j ≤ e (j+1) := sourceScalar.1
  have hEupper : e (j+1) ≤ 16 := sourceScalar.2.1
```

## Existing marker-4 branch

Keep the complete original hA4 statement. Replace its proof body with:
```lean
        exact sourceScalar.2.2.1 h4 hE4
```

## Existing marker-7 branch

Keep both complete original statements. Replace the hA7 proof body with:
```lean
        exact (sourceScalar.2.2.2 h7 hE7).1
```

Replace the hr0 proof body with:
```lean
        exact (sourceScalar.2.2.2 h7 hE7).2
```

These are the only five physical proof sites covered by this repair. Final assembly belongs to zero_gap_review. Other potential cost or elaboration sites remain outside this helper task.

## Bounded arithmetic verification

All 152 cases were checked independently in JavaScript: 76 for x=4; 76 for x=7; zero counterexamples.

- For x=4, E ranges from 4 to 13. Restricting E to 4,7,8 leaves exactly A in 5,7,8,14,16,17.
- For x=7, E ranges from 7 to 16. Restricting E to 7,8,9,10,12,13,14,15 excludes A=1,5,10,14. Every retained A=9 case has r=0.

This computational check is supporting evidence, not Lean acceptance. The integrated original target must still compile, receive its first official replay, 和 pass its unchanged public endpoint audits.
