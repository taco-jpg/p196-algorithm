# Shared growing lower boundary

Status: source complete; peer and native verification pending.

Let d be the current growing delay, lo/hi its carries, q the input, and b the next high carry. The equations d+lo=B+hi and (q+lo)%10+d+1=B imply lo=1, hi=0, d+1=B and zero remainder, since lo≤1 and all terms are natural. The quotient (q+b)/10=0 then gives q+b<10; the remainder identity forces q=9 and b=0. Transition projections give next growth1/low1/high0/delay9, whose balance is10.

This single exact boundary is used in two live branches: Bare P3→output2, and OneSeven P4→output3. It does not transport to balance0. No row, inverse, rank, trajectory, or centre queries were made. Both full theorem types and axiom queries are retained in the companion audit. Only the already accepted AZeroFullColumns module is imported.
