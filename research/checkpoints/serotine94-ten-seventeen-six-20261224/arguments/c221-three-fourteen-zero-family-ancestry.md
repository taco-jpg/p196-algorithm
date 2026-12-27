# Exact one-older-step obstruction for the saved B0 words

## Claim and boundary

The new generic theorem excludes an admissible physical source whose output starts with the three coefficients `[3,14,0]`. A physical endpoint accepts the complete supplied `PhysicalStep` and target `Prefix`, derives source-width fit from that same map, and applies the generic theorem.

Three consumers use the identical oldest words already frozen in the buffered family, the original central-eighteen family, and the fixed width-nine local countermodel. Each retains the supplied source, admissibility, exact target word, both widths, and whole map in its public type. It concludes `False` only when that additional incoming step is supplied.

This is an ancestry obstruction for these exact words. It does not exclude all B0 words, assert actual196 occurrence, or invalidate the seven outgoing physical transitions already constructed. All old source bodies and audits remain unchanged. No residue argument, accepted physical proof, finite prefix query, or original orbit computation is rerun.

## Complete public interfaces

| Endpoint | Explicit inputs | Conclusion |
|---|---|---|
| `no_output_three_fourteen_zero` | `p,L,ha,hL,h0,h1,h2` | `False` |
| `physical_no_three_fourteen_zero` | `p,target,L,N,ha,edge,prefixData` | `False` |
| `buffered_no_admissible_predecessor` | `n,p,L,ha,edge` | `False` |
| `padded_no_admissible_predecessor` | `n,p,L,ha,edge` | `False` |
| `fixed_no_admissible_predecessor` | `p,L,ha,edge` | `False` |

The raw theorem has `ha : Admissible L p`, `hL : 3 ≤ L`, and exact emitted values `3,14,0`. The physical theorem has `edge : PhysicalStep p target L N` and `prefixData : Prefix target N 3 14 0`; no source-width premise is added.

The buffered target is `BufferedFamily.c n` at width `n+25`. The original target is `PaddedFamily.c n` at width `n+21`. The fixed target is the exact `LocalCountermodel.c` at width nine.

There are five new public endpoints and 28 explicit arguments. Every audit states the complete corresponding type, applies its qualified theorem in the listed binder order, and queries its axioms. Audit execution remains pending.

## Nongrowing proof

Put `X=p 0` and `A=carry p (L-1)`. Admissibility gives `A≤1`. Total carry zero and the emitted head require

```text
0 = (X+A)/10
3 = X%10 + (X+A)%10.
```

Both numerators are below ten, so `3=2X+A`. Hence `X=1,A=1`, and the exact forward carry into column one is zero.

For `M=p 1` and `B=carry p (L-2)`, the same row requires

```text
1 = (M+B)/10
14 = M%10 + (M+B)%10
B ≤ 1.
```

If `M<10`, the quotient forces `M=9,B=1`, which emits nine. Otherwise the remainders reduce to `14=2M+B-20`. Thus `M=17,B=0`, and the forward carry into column two is one.

With `N=p 2` and `H=carry p (L-3)`, the third output would require

```text
0 = (N+H)/10
0 = (N+1)%10 + (N+H)%10.
```

The quotient makes the second remainder exactly `N+H`. The zero sum forces `N=H=0`, leaving the first remainder one. This is impossible. Three small private symbolic lemmas establish these deductions; no list of physical words or finite census is used.

## Growing proof

Total carry one gives

```text
1 = (X+A)/10
3 = X%10 + 1
A ≤ 1.
```

Therefore `X=12`. The exact overflow emission and delayed reflected digit at the next column give

```text
14 = (p 1 + carry p 1)%10 + (12+A)%10.
```

The first remainder is at most nine. The second is two or three. Their sum cannot reach fourteen. The proof uses the literal accepted `folded_delay_update` at index zero and preserves its reflected carry.

## Widths and SAME-row transport

The raw theorem uses `3≤L` before source columns zero, one, and two. All low and reflected carries come from accepted `local_facts` on that same `p,L`. The index equalities `L-1-1=L-2` and `L-1-2=L-3` are explicit.

The physical wrapper first obtains `3≤N` from the target prefix. Its only column transfers are `edge.2` at zero, one, and two. Its only width transfer is `edge.1`. It then calls the complete accepted endpoint

```lean
DecimalPrefixObstruction.input_width_ge_four
  p L 3 14 0 ha emittedPrefix (by decide) (by decide)
```

The two inequality arguments are exactly `3≠0` and `14≠0`. Thus source widths below four are handled by an existing public theorem, not omitted by an additional caller hypothesis. Small-width reflection aliases remain in the supplied admissibility record.

## Literal reductions for the three oldest words

The buffered word is `padded 6 (n+13) cFront`, with width `n+25`. The original central-eighteen word is `padded 4 (n+13) cFront`, with width `n+21`. Both front functions start `3,14,0`. The fixed width-nine word defines these three entries directly.

Each consumer proves only this fitted prefix by literal reduction and calls the one generic physical obstruction. It does not reconstruct outgoing words, carry profiles, modular residues, or the seven-step histories.

The earlier modular conclusions remain complementary facts. In particular, the buffered modular compatibility does not supply an incoming edge or actual196 membership. A direct actual196 consequence must still attach a genuine older canonical step to this same oldest word.

## Bounded reuse and dependency context

The bounded default-source searches and 21 retained source records supplied no exact matching public incoming interface. Search hits for different seven-column prefixes were not treated as incoming theorems, and no corresponding table query was executed.

The owned Issue505 comment and latest 35 saved comments were checked for an overlapping owner. VR's cache-only reply also retained no exact supplier, while explicitly limiting that statement to its cache. An initial whole-comments transport failure is recorded as an error, not as evidence of absence. These are bounded findings, not repository-wide absence claims.

The generic theorem has four source nodes and four import edges: three accepted dependencies and the new source. The combined three-consumer closure has 26 nodes and 43 project import edges; Std is the only external import. All 21 buffered-parent records, all 21 original padded-parent records, and all 20 fixed-word parent records remain byte-literal in the union. Nineteen accepted dependency bindings are reused from the existing selected-original authority. No TemporalResidues import is introduced.

## Verification status

All six new source/audit blobs were created and completely read back with matching Git SHA, SHA256, and byte counts. Author checks cover full headers, ordered applications, qualified queries, import closure, complete parent preservation, and reversible context additions.

The author checker initially split a multiline audit application after its first line. It was corrected to use complete example offsets; no source or audit bytes changed. Source-mathematical assessments are separately attributed to the author. Independent peer review, native elaboration, performance, compilation, replay, and audit execution remain pending.
