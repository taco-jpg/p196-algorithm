# Private carry lemma repair

The exact statement is preserved: for natural numbers x,a,b with x≤18, a≤1, b≤1, a=(x+b)/10 和 11=(x+1)%10+(11+a)%10, prove x=18 和 a=1.

Split a=0 or a=1. When a=0, the right summand is1, so the emitted sum is at most10, contradicting11. When a=1, the right summand is2; thus (x+1)%10=9. Since x≤18, x is8 or18. The carry equation 和 b≤1 exclude8, leaving18. The new Lean proof makes this existing bit split explicit before omega.

The compiler failure occurred in the private lemma on the first target. The two later targets were unattempted 和 contain its identical proof body, so the same exact correction is applied to all3. No public statement, imported audit, original predecessor witness, width, clock or branch alternative is changed. Compilation of these new sources remains pending.
