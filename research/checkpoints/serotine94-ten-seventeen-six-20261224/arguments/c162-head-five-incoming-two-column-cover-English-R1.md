# Head-five incoming two-column cover

## Result and scope

The new module is P196.Direct196Nongrowth.FiveSmallIncoming.
Its sole public theorem, five_small_incoming_cover, has six explicit inputs:
p, L, ha, hL, hhead, hsecond. The complete imported-type audit applies those
same six inputs in that order and queries the fully qualified theorem.

The inputs are Admissible L p, 2 <= L, nextColumns p L 0 = 5, and the
complete second-column union {0,1,4,5}. No growth mode or carry bit is an
additional premise. The output preserves the first emitted column, all
two-column carry ports, the exact growth-dependent width, and four
correlated input-pair classes. There is one common free binary port; the
classes therefore comprise eight exact local rows.

Write x0=p 0, x1=p 1, y0=nextColumns p L 0, y1=nextColumns p L 1,
c_i=carry p i, and d_i=carry p (L-i). The low start is c_0=0.
The five remaining ports c_1,c_2,d_0,d_1,d_2 are actual carries, not
independently chosen witnesses.

| Growth d_0 | Input x0,x1 | Low c_0,c_1,c_2 | High d_0,d_1,d_2 | Output y0,y1 |
|---|---|---|---|---|
| 0 | 2,10 | 0,0,1 | 0,1,0 | 5,0 |
| 0 | 2,10 | 0,0,1 | 0,1,1 | 5,1 |
| 0 | 2,12 | 0,0,1 | 0,1,0 | 5,4 |
| 0 | 2,12 | 0,0,1 | 0,1,1 | 5,5 |
| 1 | 14,0 | 0,1,0 | 1,0,0 | 5,5 |
| 1 | 14,0 | 0,1,0 | 1,0,1 | 5,5 |
| 1 | 14,9 | 0,1,1 | 1,0,0 | 5,4 |
| 1 | 14,9 | 0,1,1 | 1,1,1 | 5,5 |

The next width is L in the first four rows and L+1 in the last four.

## Exact public dependencies

The only import is P196.Foundations.LychrelDigitSums. The complete selected
Foundation source is blob 8a865176625283648a8a20dd2411ed77670eb0a2,
218799 bytes, SHA256
ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57.
It was read from the accepted source commit
5b5214b77174abf07e3b7429914164fd99096525 and fully hash-checked.

The proof uses public carry_bounded, folded_carry_transition,
next_column_no_overflow, next_column_overflow_outer,
folded_emission_overflow, and folded_delay_update. The last public formula
identifies the delayed high digit in the growing second column.
No private declaration is called or copied. No heartbeat or resource
option is introduced.

## Nongrowing branch

The public outer equation gives
  5 + 10*c_1 = 2*x0 + d_1,
with c_1=floor(x0/10), x0<=18, and d_1<=1.
These imply x0=2, c_1=0, d_1=1.

At the second column the public equations are
  d_1=floor((x1+d_2)/10),
  c_2=floor((x1+c_1)/10),
  y1+10*(c_2+d_1)=2*x1+c_1+d_2.
The complete allowed y1 union, together with the binary carry bounds,
forces c_2=1. The remaining equation is y1+20=2*x1+d_2.
For y1=0 or1 it gives x1=10 and y1=d_2.
For y1=4 or5 it gives x1=12 and y1=4+d_2.
Both values of d_2 remain present.

## Growing branch

The public outer formula is
  5+10*c_1=x0+1.
The actual high recurrence additionally gives
  1=floor((x0+d_1)/10).
Together with the coefficient/carry bounds, these give x0=14 and c_1=1.

The exact delayed emission at the second column is
  y1=(x1+1)%10 + (14+d_1)%10,
and the actual backward recurrence is
  d_1=floor((x1+d_2)/10).
Splitting only the derived binary alternatives for d_1 yields x1=0 or9.
For x1=0, c_2=0, d_1=0 and y1=5; d_2 may be0 or1.
For x1=9, c_2=1, d_1=d_2 and y1=4+d_2.

The tempting input pair (14,10) is excluded by that same backward
recurrence: d_1 must be1, making the emitted second column6. It does not
belong to the target union. No informal branch deletion is used in Lean.

## Independent finite census

The separate pure JavaScript reproducer enumerates all 10944 assignments
of x0 in1..18, x1 in0..18, and the five binary carry ports. It checks the
four carry recurrences directly, then computes emitted digits with the
ordinary remainder formulas. There are684 carry-coherent assignments,
57 with output head5, and exactly8 with the required second-column union.

For each retained row it also constructs the symmetric six-column word
  [x0,x1,10*d_2,10*d_2,x1,x0],
runs its complete ordinary carry recursion, and verifies all five ports,
both emitted columns, and the resulting word's final/penultimate zero
carries. Bounded decimal digits with a positive leading digit realize
each folded word. This verifies local realizability of every retained
port row. It does not assert membership in the orbit of196.

The census was executed only as pure V8 arithmetic. It is diagnostic
corroboration, not a Lean compilation or imported-type audit result.

## Interface comparison and later actual-history attachment

The complete StrongFourFirstHit source bb16462e2bd517e0c4c0b958cdc9bf845ee50ede
retains the SAME previous h,U at t-5, including its canonical clock,
complete incoming-column map and nongrowing head5/second0,1,4,5 branch.
The new theorem does not replace that record or assert a new predecessor.

The complete FourEntryPrevious source
ac31fe0b470c0ee998f207de36ea01a84e896551 exports
nongrowth_to_outer_ten_source, growth_to_outer_ten_source,
previous_outer_ten_source_cases, and actual196_four_run_previous_source.
Those classify predecessors of an output headed10; they do not export
this additional predecessor cover for an output headed5.
The comparison is bounded to these exact inspected interfaces, not a
repository-wide novelty assertion.

R95 NineFourteenZero source6f2a4b7a8cfef101208afe13ebb1808aff71f851 was
inspected only as a formula/interface reference. Its private helpers
were not used. The caller may later obtain the SAME actual canonical
predecessor through the existing public previous_columns API, supply
the admissibility/width facts, and instantiate this full6 theorem from
the two literal output-column equalities. That actual-history attachment
is outside this module.

## Verification status

SOURCE_ONLY_NOT_RUN. Source/audit headers are literal after the theorem-name
substitution; all six application arguments and the qualified axiom query
are present. The single import and all called public Foundation signatures
were inspected directly. No Lean compiler, native checker, proof replay,
accepted-provider acquisition, branch update, or control change was run.
