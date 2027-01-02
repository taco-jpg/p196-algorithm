# Exact decimal 4/7 reverse-multiple class

This is an original-semantics classification, not an existence proof for a Lychrel number.

Let a true-width positive decimal integer (n) satisfy (7n=4\operatorname{rev}(n)).
Write low-first digits (x_i), reflected digits (y_i=x_{L-1-i}).
The signed difference of the ordinary multiplication carries satisfies

[
7x_i-4y_i+t_i=10t_{i+1},\qquad -3\le t_i\le6,\qquad t_0=t_L=0.
]

The paired equation from the other end gives a congruence modulo 11. The signed carry range has diameter 9, so equal outside cut values force equal inside cut values. Induction proves (t_i=t_{L-i}), and solving the two column equations gives

[
x_i=t_i+2t_{i+1},\qquad y_i=2t_i+t_{i+1}.
]

Conversely, any such mirrored signed tape with both digits in ([0,9]), (t_0=t_L=0), and (1\le t_1\le4), produces literal true-width digits and the actual identities

[
T=\sum_{i=1}^{L-1}t_i10^{i-1},\qquad n=12T,\qquad \operatorname{rev}(n)=21T,\qquad f(n)=33T.
]

In particular, (n) is nonpalindromic. The quotient (3T) need not itself be a palindrome: (T=4) gives (n=48), its reversal 84, and (f(n)=132); (3T=12). The classifier also proves (-3\le t_i\le6) and (0\le t_i+t_{i+1}\le6). The converse constructs exact signed prefix/suffix cut values (not an assumption on hidden carries).

**Verification.** The adjacent `ReverseMultipleFourSeven.lean` (blob `f1bad53fec4932ea43553431adb25032d193aac2`) passed independent strict Lean 4.19 elaboration and the official kernel checker. Seven printed endpoints use only the standard axioms, and the concrete example is axiom-free.

## Analytic, scoped renewal diagnostic

Multiplying the signed palindrome (T) by 33 has symmetric signed coefficients (a_i=3(t_i+t_{i+1})\in[0,18]), so they normalize by ordinary binary carries. For the same-width case, reflecting the normalized digit polynomial gives (f(33T)/33=2T-3C^*), where (C^*) is the reversed internal carry word. When there is one extra leading digit, the corresponding formula is (11T-3C^*), using the full reflected carry word. Literal symmetric normalization in the first case forces all carries zero, producing a palindrome. Even allowing a signed representation change in the first case cannot avoid this: carry-gauge difference lies in ([-1,1]); at the paired cut, (10a'+b'=a+10b+3(c_i-c_{\bar i})). Starting from zero, the right side is 0 or ±3, while the allowed left side excludes ±3; induction forces zero gauge and mirrored carries.

There is a natural three-clock attempted renewal: from signed tape with endpoint (t_1=1), the physical calendar is F,G; if the resulting 4/7 tape is restored at the same signed width, its endpoint must be 4 (the actual (33T) now has one extra digit). A subsequent F could give endpoint 1 at rank+1. But exact prefix constraints rule out repetition of this selected role:

* To get the necessary units 2 after F,G, the first and second high carries feeding the leading column must both be zero. This forces the initial tape's second interior digit (t_2=0).
* For the weighted carry word (H=2C+D), its first low and high entries are zero and its second low entry is zero. The candidate rank-unchanged tape with endpoint4 has second digit congruent to (-3H_{\mathrm{ref}}) modulo 10, and digit bounds force it to be 0 or1 (respectively (H_{\mathrm{ref}}=0) or3).
* In the third-clock growth-axis formula, both the natural coefficient word and required signed tape lie in ([-3,6]), so a zero-value correction cannot change any coefficient (differences have magnitude at most 9). The carry adjacent to the endpoint4 is forced 1. The new endpoint is 1 but its second digit is 1 or2, not 0. A further selected F,G,F renewal therefore cannot start.

This last diagnosis is an analytic prefix obstruction to the specific three-clock signed-role recurrence. It is not a general variable-age impossibility, nor an assertion that all 4/7 reverse multiples terminate. The classification theorem is the independently kernel-checked contribution.
