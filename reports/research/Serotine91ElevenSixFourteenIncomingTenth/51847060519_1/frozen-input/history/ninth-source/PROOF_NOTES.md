# IncomingNinth: conditional SAME-row continuation

Source-only; independent source review and original native acceptance remain
pending. The sole direct import is IncomingEighth at
`81b36114ec67df8a011b101e999b6a3efaa731c5`.

Use the same three incoming growths `f/F -> a/A -> e/E -> u`, with
`A=F+1`, `E=A+1`. Write `back_q(i)=carry q (width(q)-i)` and
`low_q(i)=carry q i`. Every carry belongs to its supplied row.

## Exact index-seven solution

The parent gives `7<F`, `a6=13`, `f6 in {7,16}`,
`low_a(7)=back_a(6)=1`, `low_e(7)=0`, `back_e(7)=1`,
`6<=a7<=17`, `9<=e7<=12`, and `u7=e7%10`.
The sole new current premise `u7=9` forces `e7=9`; carry recurrence
then gives `low_e(8)=0` and `back_e(8)=1`.

The second growth at index seven gives
`output_a(7)+back_a(7)=6`. Combine this with
`back_a(7)=(a7+back_a(8))/10` and
`output_a(7)+10*low_a(8)=a7+1`.
The explicit cases `a7<=8`, `a7=9`, and `a7>=10` leave exactly
`a7=14`, `low_a(8)=1`, `back_a(7)=1`.

For either `f6=7` or `f6=16`, the first growth reduces to
`f7+back_f(7)=7+10*low_f(8)`. Its exact reflected recurrence yields
`f7=7` or `f7=16`. Width `F=8` would reflect `f7` to `f0=18`,
contradicting either value. Thus `8<F` precedes every index-eight
interior equation.

## The next current restriction

The first growth gives `6<=a8<=17`. The second is
`e8=output_a(8)+4+back_a(8)`, with
`output_a(8)+10*low_a(9)=a8+1` and
`back_a(8)=(a8+back_a(9))/10`.
For `a8<=8`, `e8=a8+5<=13`; for `a8=9`, the output is zero;
for `a8>=10`, `e8=a8-4<=13`. The actual reflected cut
`back_e(8)=1` supplies `e8>=9`.

The third growth has delayed high contribution
`e7+back_e(8)-10*back_e(7)=9+1-10=0`. With `low_e(8)=0`,
this gives `u8=e8%10`, hence `u8<=3` or `u8=9`.
This source does not force `u8=9`; that requires a separate outgoing
cut premise, outside this incoming scope.

## Complete parent and SAME actual rows

Both physical and canonical endpoints retain their complete IncomingEighth
conclusion as the first conjunct, then append fourteen facts. Their only new
premise is the SAME `U7=9`, retaining the parent's `U6=9`.

The actual endpoint keeps the supplied `f,a,e,d` at `t-3,t-2,t-1,t`.
Its canonical transport is copied exactly from the parent; accepted ThirdGrowth
supplies the widths, growth bits and `f0=18`. The qualified width API derives
subtraction room internally. No public age hypothesis is added.

The current-only endpoint constructs those same-time canonical predecessors
and returns `12<=L` and `U8<=3 or U8=9`, using `L=F+3` and `F>=9`.
It has no future-clock, palindrome, first-hit or extra actual width premise.
All three full audit types are expanded from the actual source signatures.
No inverse query, orbit evaluation, census or unbounded induction occurs.
