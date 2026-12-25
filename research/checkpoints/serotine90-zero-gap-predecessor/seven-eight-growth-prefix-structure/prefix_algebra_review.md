# Independent growth-prefix source/API 和 F8 specialization review

**Verdict: PASS for the saved generic prefix source; the proposed F8 specialization algebra is coherent.** No concrete source/API or boundary correction found. The specialization has not yet been reviewed as a complete Lean source, 和 neither result is claimed native-accepted here.

Reviewer: `/root/zero_gap_review`  
Repository: `taco-jpg/p196-algorithm`

## Exact sources

- Generic prefix partial: `d1c7b4f9118369220df0462ea4c19a65f1e5ed5f`,7427 UTF-8 bytes.
- Root notes: `3b2436fc89b427853d9aab70e63beb4d4d18df2e`.
- Precursor support source: `4cba851af47ea82567d074609074f0504035416d`; independent source/API review `aa3bbdea7f67b411b34a1376800af1b8b042752b`.
- Accepted Foundation API: `8a865176625283648a8a20dd2411ed77670eb0a2`.
- Existing supplied positive model: `ae322ac6facf0d4157caf788e949417123605d7c`; its parser-only repair `2ccb33c159943e92643c159f2462545d18337cd7` does not change this mathematics.

## Exact generic contract

The source's sole direct import is `ZeroGapSevenEightGrowthPredecessorStructure`. Its single current public audit is `growth_predecessor_nine_prefix_four_entry`. It assumes the SAME finite source p is Admissible at width L, terminal carry1,3<=j,j+1<L, actual emitted coefficients9,9,10 at0,1,2, emitted9 on[3,j), 和 emitted4 atj.

The conclusion records source18,0,9 at0,1,2; low carries1,0 at1,2; reflected carries0,1 atL-1,L-2; the entire closed state interval3<=i<=j; source p(j)=14; outgoing low carry p(j+1)=1. The defined state is exactly p(i-1)=9, carry p i=0, carry p(L-i)=1. Thus the advertised p(i)=9 for2<=i<j follows by applying the state at i+1. No arbitrary inlet or predecessor-existence premise is introduced.

## Prefix source checks

1. The outer equation uses the public `next_column_overflow_outer` with the actual terminal carry1. Together with the actual reflected quotient at0, p0<=18 和 a binary high inlet, emitted9 forces p0=18 和 carry p1=1. The alternate arithmetic value8 cannot have the required terminal quotient1.

2. `initial_nine_ten_source` uses the same consecutive source B,C 和 actual carries b,h,i,z. In its h=0 branch, emitted9 forces B=0; emitted10 then forces C=9,i=z=1. In its h=1 branch, B=9,b=i=1 makes the second emitted equation demand a decimal remainder10, impossible. All quotient premises correspond to the same source, with no independent replacement bits.

3. `interior_emission` rewrites the public overflow equation using source symmetry at L-i. The exact identity L-1-(L-i)=i-1 requires0<i<L, which is supplied. It produces (p i+carry p i)%10+(p(i-1)+carry p(L-i))%10.

4. The actual initial reflected indices are L-1,L-2,L-3. The source obtains them from `folded_carry_transition`, with L-1-1=L-2 和 L-1-2=L-3. Forward carries2 和3 are the defining carry recursion, not imported row aliases.

5. The state at3 records p2=9, low3=0, high L-3=1. This matches the induction seed even when j=3, where the emitted-nine interval is empty.

6. For a state at i, the emitted-nine equation reduces to p(i)%10=9. The actual high quotient1 then forces p(i)=9 和 the next inward high carry1; low(i+1)=0 follows from p(i)=9 和 low(i)=0. The state after the step is at i+1, with high index L-(i+1).

7. The induction handles n+1=3 separately; otherwise3<=n<n+1<=j supplies the exact hpre range. The inherited hypothesis j+1<L supplies every interior/source bound. Its zero case closes from3<=0 without needing a source index assumption.

8. At the marker j, the same state reduces the emitted4 equation to p(j)%10=4. The actual high quotient1 excludes p(j)=4, leaving14. Its actual low0 gives outgoing low1.

9. The source uses the exact public Foundation signatures for `carry_bounded`, `folded_carry_transition`, `folded_emission_overflow`, `next_column_overflow_outer`. `DecimalDigits.output` is qualified at the unfold site, avoiding the earlier shadowed-output failure.

10. The saved source has no sorry/admit/native_decide/custom axiom/by_contra token. The local arithmetic contexts are small; simplification/recursion sites use symbolic indices with explicit bounds. No completed-goal sequencing pattern like `simp; omega` was found. This remains a source inspection, not an elaboration guarantee.

## Additional following-source coefficient

Let Q=nextColumns p L, B=p(j+1), a=carry p(j+2), h=carry p(L-j-1), z'=carry p(L-j-2). The proved source marker gives p(j)=14 和 carry p(j+1)=1. The actual emitted coefficient is

```text
Q(j+1) = (B+1)%10 + (14+h)%10 <= 9+5 = 14.
```

If Q(j+1)=8+9*carry Q(j+2), the nonnegative carry must therefore be0, so Q(j+1)=8. This step does not need an independently assumed binary bound on the target carry.

The same source quotient h=(B+z')/10 和 B<=18, h,z'<=1 then give precisely the two local possibilities B=3,h=0,a=0 or B=12,h=1,a=1. Hence B=3+9*a, with a still the actual source carry p(j+2). This is a necessary implication only; it assigns no new inlet independently.

## Exact reflected outer coupling to the precursor window

For k=j+6,s=k-4=j+2,L=2*k+1=2*j+13, the relevant indices are:

| Quantity | Exact index |
|---|---|
| Window inlet a | carry p s = carry p(j+2) |
| Delayed cut m | carry p(s+9) = carry p(j+11) |
| Delayed source index | s+9=L-s |
| Its symmetric source index | L-1-(s+9)=j+1 |
| Central source coefficient | p(s+4)=p k |

Since j>=3, s+9<L. Thus this delayed term is an ordinary output, not the appended terminal digit. The definition of extended plus actual source symmetry gives exactly

```text
z := extended p L (s+9) = (3+9*a+m)%10.
```

For actual bits a,m<=1, a+z=3+m. This additive identity is a convenient equivalent to z=3-a+m 和 avoids any extra natural-subtraction normalization in Lean.

## Consequences of the existing support predicate

- **Rigid16 family:** it fixes a=0,m=1,z=7. The actual reflected formula instead gives z=4. Thus this family cannot meet the supplied prefix.
- **Exceptional11 family:** it fixes m=1 和 a+z=2. The same formula gives a+z=4, again impossible.
- **Regular11 family:** write b=carry p(s+1). The existing support gives m=b 和 r+a+z=9+b. Substitution of a+z=3+b yields r=6. Its existing parity clause r%2=carry p(s+5) therefore gives central outgoing bit0; p(s+4)=r+9*carry p(s+5)=6.

Consequently the proposed specialization correctly retains only t=0,c=1 和 the regular family with r=6. It retains the other real carry variables in that family; it does not assert all such arbitrary bit combinations occur.

## Positive-model compatibility

The already supplied central11 collision has j=8,k=14,s=10,L=29,r=6; its window is[4,1,8,5,6], all cuts s..s+9 are0, extended(s+9)=3. Here a=m=b=0 和 a+z=3, so the required outer balance is6+0+3=9. Its source p(j)=14,p(j+1)=3 agrees with the new prefix. The proposed necessary specialization preserves this known positive model.

## API overlap 和 scope

The checked Foundation supplies the carry/emission/symmetry primitives, while4cba supplies the already-reviewed complete local support classification. The new source reuses those primitives 和 adds the actual9,9,10...4 prefix coupling; it does not duplicate4cba's branch proof. Root's recorded targeted API/ownership query6998 remains a bounded no-match for an exact9910 inverse. This review makes no repository-wide or all-researcher absence claim.

No native proof or controller was run, no ref or claim changed, no inverse search/census repeated, no actual196 reachability asserted. Root retains the new specialization authoring 和 its eventual native gate.
