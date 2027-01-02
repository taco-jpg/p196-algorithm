# Descent-valley mask: actual nonuniform Pal9 common-future role

This is a separate actual safe component, **not yet proved connected to the cyclotomic count-repair component**. It introduces an arbitrary count j≥1 and an exact Pal9 rank-one role with period6 in a nonuniform descending mask.

Let U=(424212)^j424 (decimal string), E=(101001)^j101. Both the first source N=9U and binary-mask F=99E are positive, with width 6j+4; U is a palindrome. Let P=999(811899)^(j−1)8118999=999(8118 99)^(j−1)8118 999, literal palindrome of width6j+4. Original reverse-and-add has diagram N→F→Y→V, 10P→V, V=11P. All five displayed vertices are nonpalindromic, Y and 10P have width6j+5, V width6j+6.

The origin of the mask is the pal amplitude sequence (2,1)^j2 over a triple (2,1,2). The signed lag1 difference of U determines the true borrow tape of 9U. Up and down transitions within each triple produce 101, except at the boundary where a high triple drops to a low one, changing the leading digit to0. Hence the alternate borrow mask (101001)^j101. The true width of F is one less than the full-width binary99 orientation: its leading block is 9999.

## Exact normalized blocks

Base X=10^6. Each row is low-to-high [low] ++ [middle]^(j−1) ++ [cap], with width6 for low/middle blocks and indicated cap widths. This is the actual numeral interpretation in Lean, not a surrogate word machine.

| row | low | middle | cap | cap width |
|---|---:|---:|---:|---:|
| U | 212424 | 212424 | 424 | 3 |
| E | 001101 | 001101 | 101 | 3 |
| N | 911816 | 911817 | 3817 | 4 |
| F | 108999 | 108999 | 9999 | 4 |
| Y | 128998 | 128997 | 19997 | 5 |
| Q (=P) | 118999 | 118998 | 9998 | 4 |
| 10P | 189990 | 189981 | 99981 | 5 |
| V | 308989 | 308979 | 109979 | 6 |

Multiplication U→9U, E→99E, Q→10Q and Q→11Q are exact original block traces. Q is palindromic by literal reversal: since f(10Q)=11Q and 10Q has one trailing zero, reverse10(Q)=Q. This proof has all actual leading-width guards. No inference from only a padded reversal.

For f of source with cap width d, the carry rule at each block adds 10^d times its exact padded reversed reflected block plus the incoming carry. Initial carry is padded rev of cap, final carry plus old cap is output cap. There is a single-block base case j=1 and, for j≥2, a low prefix, j−2 repeated interior blocks with invariant carry, then high suffix. Exact incoming/middle/outgoing carries are:
- N→F: 7183,7182,6182.
- F→Y: 9999,9998,9998.
- Y→V: 79991,79982,89982.
- 10P→V: 18999,18998,9998.
These are the original normalized carry balances in DescentValley.lean, not a finite-state forecast. Actual nonpal for the first four source values follows by comparing f(n) mod10^6 with 2n mod10^6; shared V's reverse residue is 979901, not308989.

Independent literal verifier: j=1..150, all exact factors, width, pal quotient and five nonpal vertex checks, original common future. This establishes a family of finite safe common-future joins. It does not establish recurrence or a finite Lychrel seed, and specifically does not identify this amplitude-valley sign mask with the amplitude-mountain mask of CyclotomicCountRepair.
