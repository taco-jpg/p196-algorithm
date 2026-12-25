# Independent complete source/API review: GrowthPredecessorStructure

**Verdict: PASS, source/API review only. Native acceptance remains pending.** No source correction was found.

## Exact target

- Source Git blob: `4cba851af47ea82567d074609074f0504035416d`.
- Size: 24,868 UTF-8 bytes; 594 split lines.
- Module: `P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure`.
- Sole import: `P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction`.
- Ordered public audits: `odd_growth_correlated_suffix_predecessor_structure`; `physical_growth_correlated_suffix_predecessor_structure`.
- The full physical-branch prefix from `f75db8568dcebd3ba6eae9c580ef6cfa09bf919d` is byte-identical. The scalar/support declarations match `c5e46832f9c19c924324a35898409a2cabaf1639` through their last declaration; only the following separator changed when physical assembly was appended.

## Mathematical result checked

For one admissible predecessor p of odd width2*k+1, k>=4, with actual terminal carry1, the actual successor suffix `[7+9*t,5,9,13,2+9*c]` and bounded selectors imply `t+c=1`. The result retains the actual predecessor carries rather than replacing them with independently selected bits.

The t1/c0 family has coefficients `[9,15,3,9,12]`, cuts s..s+9 equal `[0,0,1,0,0,1,1,0,1,1]`, and delayed `extended` value7. For t0/c1 the ordinary family has parameter2<=r<=7, five coefficients `[r-2+9*b,7-r+9*d,r+2+9*e,11-r+9*f,r+9*g]`, reflected cuts b,d,e,f, parity r%2=g, and the actual outer tie. The exceptional family `[15,9,9,3,8]` retains its nine specified cuts and the outer tie a0+extended=2. These are necessary descriptions, not occurrence or sufficiency claims.

All five emissions were checked against the literal shared-carry system. In normalized width2*s+9, the predecessor reflection uses s+(8-i); the delayed growth output uses s+(9-i); the raw outer carry uses s+(10-i). These distinct indices are preserved in the proof. The raw carry pairs for emissions1..4 are respectively(2,9),(3,8),(4,7),(5,6).

The scalar derivation was reviewed independently before the physical assembly: record `354f63b06e9d452b8f4d1a06f6a0903776e5b49d`,5,743 bytes,exact readback. The completed source follows the announced families. It reuses the existing public zero/zero exclusion directly.

## Boundary and retained positive example

At k4/s0, `extended p (2*k+1) (s+9)` is the terminal carry1. The rigid branch would require7. The ordinary branch would have b=carry p L=1 and r+1=10, contrary to r<=7. The exceptional branch would require0+1=2. Thus the source does not accidentally treat the top carry as an interior digit or impose an unannounced s>0 premise.

The supplied positive model `ae322ac6facf0d4157caf788e949417123605d7c` survives: k14,s10,r6 yields `[4,1,8,5,6]`, ten zero window cuts, and delayed digit3. The parity and outer tie are correct. This was one direct check of the supplied literal row, not a new inverse search or finite-state census.

## Public interfaces

```lean
theorem odd_growth_correlated_suffix_predecessor_structure
    (p : Nat → Nat) (k t c : Nat) (hk : 4 ≤ k)
    (ha : Admissible (2*k+1) p)
    (hc : carry p (2*k+1) = 1)
    (ht : t ≤ 1) (hcbit : c ≤ 1)
    (hfirst : nextColumns p (2*k+1) (k-4) = 7+9*t)
    (hfive : nextColumns p (2*k+1) (k-3) = 5)
    (hnine : nextColumns p (2*k+1) (k-2) = 9)
    (hthirteen : nextColumns p (2*k+1) (k-1) = 13)
    (hcentre : nextColumns p (2*k+1) k = 2+9*c) :
    t+c = 1 ∧ GrowthPredecessorSupport p k t c

theorem physical_growth_correlated_suffix_predecessor_structure
    (p q : Nat → Nat) (k : Nat) (hk : 4 ≤ k)
    (ha : Admissible (2*k+1) p)
    (hc : carry p (2*k+1) = 1)
    (hnext : ∀ i, i < 2*k+2 → nextColumns p (2*k+1) i = q i)
    (hfirst : q (k-4) = 7+9*carry q (k-3))
    (hfive : q (k-3) = 5)
    (hnine : q (k-2) = 9)
    (hthirteen : q (k-1) = 13)
    (hcentre : q k = 2+9*carry q (k+1)) :
    carry q (k-3)+carry q (k+1) = 1 ∧
      GrowthPredecessorSupport p k (carry q (k-3)) (carry q (k+1))
```

## Public support predicates

```lean
def RigidSixteenPrecursor (p : Nat → Nat) (L s : Nat) : Prop :=
  p s = 9 ∧ p (s+1) = 15 ∧ p (s+2) = 3 ∧
  p (s+3) = 9 ∧ p (s+4) = 12 ∧
  carry p s = 0 ∧ carry p (s+1) = 0 ∧ carry p (s+2) = 1 ∧
  carry p (s+3) = 0 ∧ carry p (s+4) = 0 ∧
  carry p (s+5) = 1 ∧ carry p (s+6) = 1 ∧
  carry p (s+7) = 0 ∧ carry p (s+8) = 1 ∧ carry p (s+9) = 1 ∧
  extended p L (s+9) = 7

def RegularElevenPrecursor (p : Nat → Nat) (L s : Nat) : Prop :=
  ∃ r : Nat, 2 ≤ r ∧ r ≤ 7 ∧
    p s = r-2+9*carry p (s+1) ∧
    p (s+1) = 7-r+9*carry p (s+2) ∧
    p (s+2) = r+2+9*carry p (s+3) ∧
    p (s+3) = 11-r+9*carry p (s+4) ∧
    p (s+4) = r+9*carry p (s+5) ∧
    carry p (s+9) = carry p (s+1) ∧
    carry p (s+8) = carry p (s+2) ∧
    carry p (s+7) = carry p (s+3) ∧
    carry p (s+6) = carry p (s+4) ∧
    r%2 = carry p (s+5) ∧
    r+carry p s+extended p L (s+9) = 9+carry p (s+1)

def ExceptionalElevenPrecursor (p : Nat → Nat) (L s : Nat) : Prop :=
  p s = 15 ∧ p (s+1) = 9 ∧ p (s+2) = 9 ∧
  p (s+3) = 3 ∧ p (s+4) = 8 ∧
  carry p (s+1) = 1 ∧ carry p (s+2) = 1 ∧ carry p (s+3) = 1 ∧
  carry p (s+4) = 0 ∧ carry p (s+5) = 0 ∧ carry p (s+6) = 0 ∧
  carry p (s+7) = 0 ∧ carry p (s+8) = 0 ∧ carry p (s+9) = 1 ∧
  carry p s+extended p L (s+9) = 2

def GrowthPredecessorSupport (p : Nat → Nat) (k t c : Nat) : Prop :=
  (t = 1 ∧ c = 0 ∧ RigidSixteenPrecursor p (2*k+1) (k-4)) ∨
  (t = 0 ∧ c = 1 ∧
    (RegularElevenPrecursor p (2*k+1) (k-4) ∨
      ExceptionalElevenPrecursor p (2*k+1) (k-4)))
```

## Detailed bounded checks

| Check | Subject | Result | Evidence / implication |
|---|---|---|---|
| 01 | Immutable complete source | PASS | Complete blob4cba851af47ea82567d074609074f0504035416d was fetched and read in full:24868 UTF-8 bytes,594 split lines. It extends the entire physical partial f75db856 prefix exactly. |
| 02 | Imports and audits | PASS | Sole import is ZeroGapSevenEightEvenBoundaryGrowthObstruction. Exactly two public theorem declarations and the two matching ordered #print axioms commands; no extra audited scope. |
| 03 | Scalar/support preservation | PASS | Exact through the last scalar helper; only the separator before added physical assembly differs from c5e468. |
| 04 | Exact source window | PASS | With s=k-4 and k>=4, predecessor width is2*s+9. Its central coefficient is p(s+4), with original symmetry across s+8-i. No reflection of the successor is substituted for predecessor symmetry. |
| 05 | width geometry | PASS | L=2*s+9; forward reflection uses s+(8-i), growth delayed digit uses s+(9-i), raw outer carry uses s+(10-i). All active bounds include s=0. |
| 06 | extended top | PASS | emit0 retains extended p L(s+9); its bound splits on n<L. No output substitution at the top digit. |
| 07 | real low recurrence | PASS | WindowData.low is definitional carry recursion; all five source coefficients and ten cuts belong to the same p. |
| 08 | real high recurrence | PASS | WindowData.high uses folded_carry_transition with original p symmetry; actual outer9 cut is included. |
| 09 | raw emissions | PASS | raw1..4 retain the respective low+outer carry pairs (2,9),(3,8),(4,7),(5,6). |
| 10 | rigid port chain | PASS | t1 branch derives A9,a0,l1,z7; B15,d1; C3,i0; D9,e0,f0,h1,g1; Z12,c0. All quotient helper arguments and symmetry directions align. |
| 11 | rigid tuple | PASS | Five coefficient equalities, ten carry equalities, then delayed7 appear in the declared order. |
| 12 | eleven centre bridge | PASS | The D scalar receives U=(C+h)%10,V=(Z+f)%10, genuine low e/high g, and output13/11; h=f correctly rewritten into raw3 and highC. |
| 13 | regular aliases | PASS | hei=e=i and hdl=d=l are reversed exactly where the scalar helpers and reflected-cut conclusions require i=e,l=d. |
| 14 | regular tuple | PASS | Witness r; bounds; five coefficient forms; high cuts9,8,7,6 matched to low1,2,3,4; parity; actual outer tie. |
| 15 | exception tuple | PASS | Five coefficients, nine actual cuts1..9, and a0+extended=2; no unproved a0=0 inserted. |
| 16 | source proof scope | PASS | No finite census/native_decide/sorry/custom axiom/by_contra; only narrow scalar/geometry omega and small numeral decide. |
| 17 | physical context | PASS | Actual arithmetic is delegated to narrow helpers; no new physical full-context omega added. |
| 18 | Generic public parameter contract | PASS | The theorem receives p,k,t,c, original admissibility/growth, binary bounds on t/c, and five literal actual nextColumns values. It returns complementarity together with the actual-p support predicate; no converse or predecessor existence is asserted. |
| 19 | Width reindexing | PASS | window_reindex supplies2*(k-4)+9=2*k+1 and the four interior positions. Every admissibility, carry, emission, and final support rewrite uses those same equalities. k=4 is included. |
| 20 | Reuse of accepted zero/zero exclusion | PASS | For t0/c0, the theorem directly calls public odd_growth_inner_suffix_impossible with its exact original parameter order and the five original physical values. No new reproof or copied standalone exclusion appears. |
| 21 | Other generic branches | PASS | t0/c1 calls eleven_window_structure; t1 calls sixteen_window_rigid, which itself forces c0. The conjunction t+c=1 and GrowthPredecessorSupport use the same selector equalities and source shape. |
| 22 | Actual supplied-target relation | PASS | The physical adapter requires equality of nextColumns p(2*k+1) and the supplied q at every i<2*k+2. It never assumes or derives infinite-tail equality. |
| 23 | Exact successor width and admissibility | PASS | Terminal carry1 yields nextWidth p(2*k+1)=2*k+2. Exact Foundation NormalizationBridge.admissible_next plus admissible_congr transfer admissibility to the SAME supplied finite q. The namespace and argument order were verified in original Foundation. |
| 24 | Actual target selector cuts | PASS | The target selectors are literally carry q(k-3) and carry q(k+1). successor_window_indices bounds both cuts and all five selected target positions; carry_bounded supplies both binary hypotheses from derived q admissibility. |
| 25 | Finite target coefficient transport | PASS | All five adapter emissions use (hnext index bound).trans the corresponding literal q suffix fact, preserving width2*k+2, source p, and target q. No independent inlet substitution is introduced. |
| 26 | Boundary k4/s0 | PASS | At s0 the delayed index s+9 equals the predecessor width. extended remains the terminal carry1, rather than a nonexistent interior digit. All carry bounds include the outer cut at L. Each necessary family is consequently impossible at this boundary, consistently with the raw equations. |
| 27 | Known positive model survives | PASS | For the supplied ae322 predecessor, k14,s10,r6, p(s..s+4)=[4,1,8,5,6], all ten window cuts0, and extended at s+9 is3. The ordinary predicate and outer tie6+0+3=9 both hold. Only this supplied row was evaluated; no census or search. |
| 28 | Non-existence versus necessity | PASS | The source establishes only necessary inner structure for a supplied growth edge. It does not exclude the surviving ordinary/exceptional families, claim arbitrary bit choices are sufficient, choose preceding ancestry for actual196, or assert actual orbit occurrence. |
| 29 | Lean source hygiene and local proof scope | PASS | No sorry/admit/native_decide/custom axiom/by_contra token occurs. DecimalDigits.output is explicitly qualified in the emission helper. All omega invocations are in narrow scalar/index helpers; numeral decide calls serve only fixed small arithmetic facts. |
| 30 | Execution and mutation boundary | PASS | Review used immutable Git reads, source comparisons, and one supplied positive-row carry calculation. No Lean/Lake/controller execution, old proof replay, inverse enumeration, payload acquisition, ref mutation, or source modification. |

## Exact API custody

Foundation blob `8a865176625283648a8a20dd2411ed77670eb0a2` was used to verify `Admissible`, `carry_bounded`, `DecimalDigits.output_bounded`, `extended`, `folded_carry_transition`, `folded_emission_overflow`, `next_column_overflow_interior`, `nextWidth`, `NormalizationBridge.admissible_next`, and `NormalizationBridge.admissible_congr`. The latter two namespace-qualified calls derive successor admissibility from the supplied predecessor and then transfer it across the complete finite equality.

Prior exclusion source `1a5c1941a5313f44ba449c4189edd970e1e39b74` was read for the exact public `odd_growth_inner_suffix_impossible` type. The new t0/c0 application has identical original parameters and five emission premises; the exclusion itself is not re-proved.

## Limits

This review checks the complete source, its mathematics, actual variable alignment, public APIs, boundary behavior, and expected elaboration structure. It is not a native compiler/kernel verdict. No theorem was compiled or replayed, no artifact payload was acquired, and no ref, active source, or workflow was changed. The supplied-q adapter assumes the actual complete growth relation; it does not manufacture a predecessor, an earlier actual196 row, or any orbit reachability fact.
