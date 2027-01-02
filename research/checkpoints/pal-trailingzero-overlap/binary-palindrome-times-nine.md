# Binary-palindrome borrow gauge gives a genuine ×9 safe-component edge

**Theorem (all parameters).** Let C be a positive ordinary decimal palindrome of width t≥2, all digits 0 or 1, and R=10^r, r≥1. Put N=(R−1)C, L=t+r. Assume that N has true decimal width L. Then 9N also has true width L, both sources have identical complete folded raw digit sums, and their original numeric reverse-add has one and the same positive nonpalindromic successor of width L+1. Thus N and 9N are in the same safe component of the original reverse-add graph.

Sufficient hypotheses for the true-width guard are (i) r≥t (disjoint blocks, t≥2), or (ii) r≥2 and the palindrome starts with two consecutive ones (includes arbitrary overlapping palindromic payload). More generally it is sufficient to have a one among the r−1 digits immediately below the leading one. The exact guard is the absence of a borrow into the top column, as follows.

## Literal normalization

Index decimal digits from the units, padding c_i=0 outside 0≤i<t. Then c_i=c_(t−1−i) on all integer indices, c_0=c_(t−1)=1. The signed coefficient column of N is
a_i=c_(i−r)−c_i for 0≤i<L,
so a_i∈{−1,0,1}. Its reflection is a_(L−1−i)=−a_i, by the padded palindrome identity.

Let b_(−1)=0 and let b_i be 1 iff a_i−b_(i−1)<0, else 0. The true decimal digit of N padded to L is d_i=a_i−b_(i−1)+10b_i. All these digits are 0..9, the final borrow is b_(L−1)=0 (since top signed coefficient is 1), and summing the digit polynomial cancels all borrow terms, giving exact N.

For 9N the signed coefficients are 9a_i. The same recurrence uses the same borrow bits: for a_i∈{−1,0,1} and an incoming bit b, a_i−b<0 iff 9a_i−b<0. Its padded true digits are e_i=9a_i−b_(i−1)+10b_i, in 0..9, again final borrow0 and the normalized integer exactly 9N. Consequently
e_i−d_i=8a_i,
and every reflected raw sum agrees:
e_i+e_(L−1−i)=d_i+d_(L−1−i).
This includes the true doubled odd center whenever L is odd (anti-symmetry forces a_center=0). No independent carry choice, modulo-only equality, or truncation is used.

The top padded digits are d_(L−1)=1−b_(L−2) and e_(L−1)=9−b_(L−2). Thus the exact true-width guard for N is b_(L−2)=0, and under it both numbers have true width L. If r≥t, shifted c_0=1 at column r<t+r−1 clears any borrow, and all subsequent signed coefficients before the top are nonnegative. If r≥2 and c_(t−2)=1, signed column L−2 is +1, which clears the borrow. The more general sufficient condition follows identically by locating any shifted one strictly below the top in the nonnegative high-only region i≥t. No statement is asserted in the missing-width case.

## Safety and genuine same future

At units, a_0=−1, so d_0=9 and e_0=1. Under the true-width guard the top digits are 1 and 9, respectively. Hence both N and 9N are nonpalindromic. Their full folded sums coincide, so summing the raw symmetric digit polynomial gives equality of the literal original numeric reverse-add, not just an abstract carry state.

The shared sum has units0 (outer raw sum10), final leading carry1 (top raw sum10 forces overflow regardless of its incoming bit), and width L+1. Its leading1 is unequal to its units0, so the common successor is also nonpalindromic. Thus the two genuine original safe edges end at the same protected integer.

This yields an exact arbitrarily large family of ×9 component links, including overlapping palindromic masks, and in the disjoint all-ones case recovers K/9↔K for K=(10^a−1)(10^b−1), a≥b≥2. It does not by itself yield a rank-renewal or an unbounded component. Independent checker uses literal BigInt arithmetic and width/center/raw-sum equality, testing all binary palindromes with 2≤t≤15 and all 1≤r≤t+3, including failed padded-width cases separately.

## Original-definition Lean verification

The exact proof module `BinaryPalBorrowGauge.lean` formalizes the all-width theorem above using the repository's original `DecimalDigits.value`, `Canonical`, `columnSum`, `Lychrel196.step`, and `Palindrome`. Its borrow indexing uses incoming bit `borrow c r i`, so the guard `borrow c r (t+r-1)=0` is the same as the preceding mathematical convention's `b_(L−2)=0`.

The proof establishes a balanced natural-number digit equation for both multipliers 1 and 9, telescopes it to exact positional values, and uses the padded binary palindrome to reflect the shifted source digits. The exact width guard is an equivalence with `10^(t+r-1) ≤ N`; sufficient disjoint and leading-11 guards are proved separately. The principal theorem supplies both true canonical source numerals, their equal full physical column sums, literal common original next value, nonpalindromicity of both inputs and their common successor, and a canonical representation of that successor at width `t+r+1`.

Exact source SHA `23feda340c73d9554e5239b7e6069e7c34ec3eb0` independently passed hash-matched strict Lean 4.19, warnings-as-errors, and official kernel replay (exit 0). All five printed endpoints (`width_guard_iff`, `raw_eq`, `disjoint_guard`, `leading11_guard`, `binary_pal_mask_gauge`) use only standard axioms. This confirms the exact finite safe coalescence for every admitted width; it does not establish an unbounded component.

## Exact borrow-word quotient and safe component

The companion `BinaryPalBorrowWord.lean` defines B as the positional value of the reflected incoming borrow tape over the complete padded width L=t+r. Its top padded bit is borrow 0=0, so this is precisely the word of L−1 reflected internal borrow bits in the mathematical description. Under the same true-width guard it proves the literal original identity

    step N = 99 B.

The reflected digit balance cancels the signed shift and unshifted mask contributions; the reverse shift of the borrow tape multiplies its value by ten because both the first and final borrow bits vanish. No assumption of independent borrow choices is made. It also proves `SafeComponent.Connected Lychrel196.step Lychrel196.Palindrome N (9*N)` with the original safe-component definition, using the two actual nonpalindromic common-next edges.

Exact source SHA `c025dcd50566d2d7f815aebe36127ce502830810` independently passed strict Lean 4.19 and the official kernel checker (exit 0). All four printed endpoints use standard axioms: `reflected_borrow_next` and `reflected_digit_balance` use `propext, Quot.sound`; `step_borrow_word` and `mask_connected` additionally use `Classical.choice`. Again, this certifies a genuine finite component join, not that the component is unbounded.
