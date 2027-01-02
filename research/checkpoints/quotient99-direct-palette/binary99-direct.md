# Binary decimal quotient by 99 cannot persist

Let f(n)=n+rev(n), with ordinary unpadded decimal reversal. Let C be the positive integers n=99B where every actual decimal digit of B is 0 or 1. A consecutive orbit segment wholly in C has at most two transitions. This does not assert that its members hit palindromes.

Proof. If B has width d then 10^(d-1) <= B <= (10^d-1)/9. Therefore 99*10^(d-1) <= n < 11*10^d. Either n has width L=d+1 and leading digit 9 (short), or width L=d+2 and leading digit 1 (full). Write b for units digit of B, h for leading digit of n. The units digit of n is -b modulo10. If n'=f(n)=99B' belongs to C, its units digit is -b' modulo10, but also -b+h modulo10. Thus b'=b-h modulo10 with b,b' in {0,1}. Short inputs must have b=0 and b'=1; full inputs must have b=1 and b'=0.

For a full input that makes a C-transition, n has leading1 and last9, so n' has width L+1 (sum at least 10^L). Moreover n<1.1*10^(L-1), rev(n)<10^L, hence n'<1.11*10^L. Its leading digit is 1; so n' is full, but b'=0 makes any additional C-transition impossible.

For a short input that makes a C-transition, b=0 forces a trailing0 in n. If n' has the same width, its leading digit is still9, so n' is short with b'=1 and makes no additional C-transition. If n' grows, rev(n)<10^(L-1) and n<10^L imply n'<1.1*10^L, so n' is full with b'=1 and makes at most one additional C-transition. All cases prove the bound, including d=1.

In particular, an arbitrary anti-signed decimal coefficient construction that yields 99 times a binary decimal borrow tape at every ordinary step cannot close an all-time safe orbit. Skipping clocks, changing quotient palettes, or interposing states outside C is not excluded. This is a direct arithmetic proof, not a Lean kernel certificate or a Lychrel existence result.
