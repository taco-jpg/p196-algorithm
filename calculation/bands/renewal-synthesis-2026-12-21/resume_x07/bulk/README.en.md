> **English reading copy.** This is a translated presentation of [the preserved source](README.md). Historical identifiers, paths, evidence, status, and limitations retain their original meaning; this reading copy does not revalidate them.

# Periodic bulk compatibility for the X07 counter-exchange ansatz

**Both completed predicates remain UNKNOWN. No bulk witness, decimal return, or exclusion theorem was obtained.**

This follow-up isolates the periodic interior conditions before choosing another finite collar. It reuses the exact CNF arithmetic in `../pairword_cnf.py` and the conflict-budget policy in `../cadical_swap.py`.

## Target and restrictions

The latent words remain

```text
B0(m,n) = A U^m J V^n C
B1(n,m) = D W^n E Z^m F
```

Their band lengths are `|U|=|Z|=3`, `|V|=|W|=5`; the middle collar lengths are `J=3`, `E=6`; the outer collars have equal lengths. The clocks are `101010101010` and `10101010101010101010`. The second leg returns to mode 0 with `(m,n)->(m+1,n+1)`.

The selected cell requires a **spatially nonconstant outer cross-field**. Constant outer fields, including neutral-nine or spatially constant absorbing fields, are outside its coverage. No odd-coefficient or digit-sum restriction is imposed on a periodic field. Exterior reachability, a finite centre, interface repair, and the safety of a full decimal orbit are not modeled here.

## Exact periodic transition

For a coefficient row `P[i]` of period L, keep two separate cyclic carry streams:

```text
a[i+1] = floor((P[i] + a[i])/10)
b[i]   = floor((P[i] + b[i+1])/10)

lo[i] = P[i] + a[i]   - 10*a[i+1]
hi[i] = P[i] + b[i+1] - 10*b[i]

Q[i] = lo[i] + hi[(i-g) mod L]
```

Here `g` is the prescribed growth bit for that time step. The low and high inlet bits are independent. Neither cyclic inlet is identified with the global overflow bit. This retains the neutral-nine inlet choices. A non-nine coefficient resets its incoming carry, so a nonconstant periodic row contains a carry reset; constant self-overlap rows remain allowed.

The `i-g` shift accounts for the extra leading digit in a genuine growth step. The formula is applied only to periodic interior columns, away from the physical outermost digit. `check_bulk_step.py` compares it with ordinary whole-integer decimal additions in 300 independent controls, with period lengths 1..12 and eight repeated copies. It checks the middle four copies, separated from each seam by two copies. Every tested word contains a non-nine reset. All controls passed; they validate the local offset/carry implementation, not an infinite orbit.

## Fields imposed

Measure i after the equal outer collar, with indices reduced modulo the corresponding band length. The outer fields of period 15 are

```text
P0[i] = 9 + U[i] - V[-1-i]
P1[i] = 9 + W[i] - Z[-1-i]
```

They must satisfy the 12-step and 20-step returns. The model requires nonconstancy at every outer layer. Given a closed nonconstant cycle this adds no restriction: a spatially constant periodic row maps only to another constant row, including when the row is neutral nine.

In the n-dominant region, the unbounded self-overlap fields have period 5:

```text
source: 9 + V[i-3m-J] - V[-1-i]
phase1: 9 + W[i]      - W[3m+E-1-i]
return: 9 + V[i-3(m+1)-J] - V[-1-i]
```

All five residues `m mod 5` are linked through the same digit blocks. In the opposite chamber, the period-3 fields are

```text
source: 9 + U[i]      - U[5n+J-1-i]
phase1: 9 + Z[i-5n-E] - Z[-1-i]
return: 9 + U[i]      - U[5(n+1)+J-1-i]
```

These use all three residues `n mod 3`. Every individual field retains separate cyclic carry choices; a self-overlap field may be constant.

## Why the cone model matters

The first experiment imposed both self-overlap chambers, which is appropriate for a candidate family claimed throughout an unbounded independent-counter quadrant. An infinite construction need not use that whole quadrant.

The second experiment retains only the outer field and the n-dominant period-5 fields. The cone `5n-3m >= buffer` is preserved by the proposed counter update because

```text
5(n+1)-3(m+1) = (5n-3m)+2.
```

Thus excluding the opposite chamber is a constructive relaxation with a possible invariant parameter domain. No concrete buffer, physical interface, or all-parameter return has been established here.

The swapped latent bands should not be confused with a physical macroscopic seam reversal. The folded pairword has seam locations near the same two positions `a+3m` and `a+5n`; their contributing digit words exchange roles. Carry-reset and chamber compatibility still require proof in any finite realization.

## Completed computations

| Predicate | Paths | Variables | Clauses | Conflict cap | Outcome | Solve time |
|---|---:|---:|---:|---:|---|---:|
| Outer + both self-overlap chambers | 18 | 65,023 | 261,737 | 100,000 | UNKNOWN at cap | 10.978 s |
| Outer + invariant n-dominant chamber | 12 | 53,488 | 215,438 | 200,000 | UNKNOWN at cap | 88.782 s |

Both used CaDiCaL 1.9.5. Each command also had an external 90-second process guard. Both processes ended normally with a JSON result; the solver reported conflict-budget exhaustion. Peak RSS was 103,496 KiB and 108,116 KiB respectively.

Ordered clause-stream SHA-256 values:

```text
both chambers:
d3c9711f3aca7f3c9780c71be5486bf3407e5b71c5af2e0f326fe6b0ee05417e

n-dominant chamber:
8b6d36bafde661890708d0cf01dc8be437ca7a7f2f456f49514c89c692845f20
```

UNKNOWN provides no exclusion. A future SAT result would be a periodic subsystem only; it would still need compatible finite exterior/centre data, actual whole-integer transitions, and a uniform nonpalindromic return.

## Source versions and reproduction

`bulk_compatibility_v1.py` is the exact source bytes used for the first run, preserved before adding the chamber option. `bulk_compatibility.py` is the exact source used for the second run. Their periodic-step functions are identical. The option-only revision leaves the both-chambers mathematical predicate unchanged, but the first run is associated with its preserved source hash.

From this directory:

```bash
python3 check_bulk_step.py
timeout 90s python3 bulk_compatibility_v1.py --conflicts 100000 --output bulk_nonconstant_chambers.json
timeout 90s python3 bulk_compatibility.py --chamber n-dominant --conflicts 200000 --output bulk_n_dominant_200k.json
```

The first executed command originally used the unversioned filename before preservation; `completed_runs.json` records both that command and the reproduction filename. Dependency: the parent tranche's `python-sat` environment. No searches remain running.
