# Direct carry-robust boundary invariant obstruction

Independent pivot after sparse duplicate backward rigidity. No existence claim.

For a positive integer of actual width L>=2k, let A be its k-digit leading prefix (A>=10^(k-1)) and B its k-digit trailing suffix (zero-padded). Write X=10^k and r_k for reversal within k digits. For every actual reverse-add step there is an interior carry c in {0,1}, and the new boundary state is exactly

B'=(B+r_k(A)) mod X,
C=A+r_k(B)+c,
A'=C if C<X, floor(C/10) otherwise.

The growth case really increases L by one; no outside clock is chosen. Since L is nondecreasing, the boundary abstraction remains valid forever. A nonempty set of states with A!=r_k(B), closed under both values of c, would prove genuine finite-seed existence: take any integer with a boundary in the set, and induct on actual steps regardless of the interior carry. This is a direct all-time sufficient condition, not a finite timer. It is conservative because actual carries need not realize arbitrary sequences.

The greatest such set is obtained by starting with the mismatched boundary states and repeatedly deleting any state with a successor outside the set. Exact exhaustive evaluation of this finite *boundary abstraction* (not a scan over actual seed widths) gives:

| k | states | initial mismatched | greatest closed set | deletion rounds to empty |
|---:|---:|---:|---:|---:|
| 1 | 90 | 81 | 0 | 2 |
| 2 | 9000 | 8910 | 0 | 8 |
| 3 | 900000 | 899100 | 0 | 14 |

Reproduction with integer operations only:

```python
import numpy as np
for k in (1,2,3):
    X=10**k
    lo=X//10
    r=np.array([int(str(i).zfill(k)[::-1]) for i in range(X)],dtype=np.int32)
    A=np.repeat(np.arange(lo,X,dtype=np.int32),X)
    B=np.tile(np.arange(X,dtype=np.int32),X-lo)
    live=A!=r[B]
    D=(B+r[A])%X
    succ=[]
    for c in (0,1):
        H=A+r[B]+c
        H=np.where(H>=X,H//10,H)
        succ.append((H-lo)*X+D)
    rounds=0
    while live.any():
        nxt=live&live[succ[0]]&live[succ[1]]
        rounds+=1
        if np.array_equal(nxt,live): break
        live=nxt
    print(k,int(live.sum()),rounds)
```

Thus there is no direct arbitrary-carry closure at these three fixed boundary resolutions. This says nothing about genuine whole-number trajectories, higher boundary resolutions, or a boundary abstraction augmented by proven carry correlations. Do not confuse this universal-carry obstruction with an existentially controlled head graph. The next structural question is to derive an exact inductively preserved constraint on interior carry histories rather than arbitrarily selecting their values.

Exact integer Python evaluation completed. Lean 4.19 unavailable locally; no kernel claim and no untested Lean file added.
