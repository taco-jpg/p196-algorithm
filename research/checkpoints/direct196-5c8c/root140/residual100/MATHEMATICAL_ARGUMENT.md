# Residual100: actual [4,9,15,5,11]

Status: SOURCE_ONLY_UNCOMPILED. Neither new module has been elaborated or kernel checked. The selected 4915516 scalar supplier is also retained as a pending source dependency.

## Exact result

The packet contains four public theorems and one complete history predicate.

1. Actual [1,2,8,16,2] is impossible at its own width at least six.
2. Actual [2,4,17,12,5] is impossible at its own width at least six.
3. An actual source of width at least six, final carry zero and next-column prefix [4,9,15,5,11] is impossible.
4. An actual [4,9,15,5,11] row of width at least six has a single selected actual growing predecessor with prefix [13,5,9,15,5+9*u].

The last theorem returns the entire same-predecessor history. It does not state that actual4915511 is impossible. The fifth source parameter u and final reflected carry f are binary; f remains free except at the explicitly stated small-width coincidences.

## Nongrowing branch

The original nongrowing cells, in order, give:

| Current head | Source head | Low carries after the five cells | Reflected carries after the five cells |
|---|---|---|---|
| [4,9,15,5,11] | [2,4,17,12,5] | 0,0,1,1,0 | 0,1,1,0,0 |
| [2,4,17,12,5] | [1,2,8,16,2] | 0,0,0,1,0 | 0,0,1,0,0 |

Each inverse invokes the original accepted cell API. The neutral nine in the first row has incoming ports0/0, so the accepted zero/zero-nine inverse gives source4 with reflected bit1. Other neutral-nine port configurations are not substituted here.

The existing accepted2417 growing obstruction removes the growing incoming mode of the intermediate actual row. The actual nongrowing relation then supplies one predecessor, its own width equality, canonical clock and complete map. The fifth-column equation is taken from that same full map.

The terminal actual head1 uses the existing actual-head-one growing-predecessor theorem. Its width gives positive clock. Balances(1,1) and(1,7) fix the first part of its growing trace; the output16 and the next reflected transition are incompatible with the following output2. The earlier pending4915516 private scalar theorem already states the needed contradiction for a final reverse digit at most3. It is referenced directly through the official private-name constructor; its proof is not copied or broadened.

A locally consistent nongrowing scalar profile for the terminal head is still present in the diagnostic. That is not an actual-mode proof. The actual head-one supplier is the reason this terminal row must have a growing predecessor.

## Growing branch

The growing head4 fixes the first source column13 and low carry1. The existing balance(4,5) gives source second5+9*a. The accepted private five_fifteen_source_boundary then fixes a=0, source second5, source third9, low carry after the third cell0, and reflected second carry1.

The folded reverse equation at source third9 forces the reflected third carry1. The fourth output is therefore the residue of the fourth source column. Output5 together with the reverse carry equation and the source bound18 forces that column15.

Write u for the reflected carry after the fourth cell and f for the reflected carry after the fifth. The final original equations are:

```text
u = floor((D+f)/10)
11 = (D+1) mod 10 + (15+u) mod 10
0 <= D <= 18, u < 2, f < 2.
```

They give D=5+9*u, low fifth carryu, and carry(5+9*u,f)=u. All four(u,f) choices survive these local equations. The private proof first derives D, then proves the two finite carry identities explicitly.

The complete retained physical data is:

| Item | Value |
|---|---|
| Source head | [13,5,9,15,5+9*u] |
| Low carry vector | [1,0,0,1,u] |
| Reflected carry vector | [0,1,1,u,f] |
| Cut delays | [3,6,0,5+u,(5+9*u+f)%10] |
| Final back carry | carry(5+9*u,f)=u |
| Sixth current emission | (q5+u)%10+(5+9*u+f)%10 |

The public theorem selects the actual predecessor once. The canonical row at t-1, its admissibility, R+1=n, nextWidth equality, full map for every i<n, entire four-cell OverflowTail, all physical ports and all five actualState cuts remain on that same witness.

## Width and clock boundary

The source has at least five columns from the entry width and the width-growth bound. Its specified columns exclude R=5,6,7,8:

- R5 places source9 at the odd center.
- R6 reflects source9 onto source15.
- R7 places source15 at the odd center.
- R8 reflects source15 onto source5 or14.

Thus R>=9 and n>=10. At R9 the center is5+9*u, so parity forces u=1; the far5 position coincides with low4, forcing f=1. At R10 far5 coincides with low5, forcing f=u. These are conditional restrictions. The free final bit is retained at larger widths.

The diagnostic includes an admissible R9 example, both R10 choices and all four R11 choices. These examples check that no legal physical boundary was accidentally removed; they do not establish actual occurrence in orbit196.

The existing actual_width_five_three theorem is applied to the actual predecessor itself. It gives3<=t-1 and hence4<=t. No time premise is added to the public entry.

## Reuse and qualification

The source graph has136 literal inherited accepted providers, one pending4915516 source supplier and two new targets:139 reachable project nodes,210 project import edges, with Lean/Std as the only external roots. The original accepted rows retain their exact historical qualifications. No accepted theorem was rebuilt or replayed, and no object was acquired or restored.

The full3 nongrowing audit and full1 growing audit assert all complete types. The latter also asserts the entire history predicate by reflexivity. All theorem and predicate axiom prints are present. Author checks715/0 and16 mathematical assessments are static source work, not a replacement for independent review or the native gates.

Root supplied the initial residual100 branch direction. The implementation, complete audits, width-corner argument and author checks were prepared by issue_frontier. The initial uncompiled growing source is preserved with an exact inverse for one private proof-structure revision; no native failure is attributed to that draft.

## Remaining obligation

The result leaves the actual growing source [13,5,9,15,5+9*u]. The exploratory later rows in FUTURE_BOUNDARY.md have only finite local-equation status in this packet. They do not supply a full exclusion and are not silently inserted into the public history.
