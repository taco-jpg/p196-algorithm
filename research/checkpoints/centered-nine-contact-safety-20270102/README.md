# Unconditional centered-nine epoch safety and contact guard (2027-01-02)

Status: unrestricted paper argument, executed exact Python regression, not Lean-kernel verified. No all-time witness. Sources read on main: affine-run-existence-20261231/README.md blob 66ad84aefb47ecf4e51fba825def85b58aa57e96; centered-nine-master-debt-contact-20270102/README.md blob 19a0802d3939cc01fe3033342fd18502a76b8cef; contact-immediate-rebirth-20270102/README.md blob 153876c23f527c78067b7ed296d8acee6ec6cf73; contact-rank-injective-two-clock-20270102/README.md blob f58c96eee5a33af8a154fea2d2d4c666d145b7f8; original lean/P196/Foundations/LychrelDigitSums.lean blob 8a865176625283648a8a20dd2411ed77670eb0a2, including reverse10, step, orbit, IsLychrel, DecimalLychrelExistence; lean/lean-toolchain v4.19.0. Recent commits reviewed through 2dbba6a9865866a8748e14badf1acddefdb8d972, plus stock rank budget 357043460848eb83806783b0820f67f2ab4b544a and distinct transparent multistock safety 45dee346ab1f2d44aa2f80c1925cd53b03461a67. Repository-wide novelty unconfirmed.

## Theorem 1: no palindrome during any centered-nine epoch, including contact

Let N=A 9^s C, with positive leading cap A of width m>=1, equally wide padded C, s>=1 and maximal centered-nine stock. Use the exact master cap table from the cited checkpoint. Write p=10^m, R=width-m padded reversal, H=A+R(C)+1, V=2p-C-R(A), g=[H>=p], b=[V>p], T=C+R(A)+(b-1)p. In every master branch the next equal-width cap pair A',C' satisfies

    A'-C' = 2 (mod 9).

Indeed H-T = 2-b (mod 9), since R preserves residues and p=1 (mod 9). For the flat nonborrow branch this already gives 2. For flat borrow the difference is 10H+9-8p-T = 1-8 = 2 (mod 9). For either growth branch it is H-(9-b)p-T = 2-b-(9-b) = 2 (mod 9).

Whenever residual stock remains, or at exact exhaustion, palindromicity would require A'=R_(m')(C'), contradicting the residue 2. In the sole overshoot regime (s=1, g=0, b=1) the actual output is H 8 T and H-T=1 (mod 9), so it too is nonpalindromic. These are actual decimal widths, not virtual stock states. By induction on the exact master recurrence, EVERY strictly positive iterate up to and including first contact is nonpalindromic, for every starting cap and stock length. No hypothesis of initial nonpalindromicity is needed for the positive-time conclusion. In particular this upgrades all previous X_s=904 9^s 508 stock-epoch safety checks to an unrestricted proof, for both parities and all ranks. The first contact is finite by the earlier master debt result.

## Theorem 2: precise first postcontact safety guard

Let W denote the literal stock-free first contact and Y=step(W). Then

    Palindrome(Y) iff the contact was growing exact exhaustion
                       and every raw mirrored digit sum of W is <=9.

For flat exact exhaustion (s=2, g=0, b=1), both Y and step(Y) are always nonpalindromic. For flat overshoot (s=1, g=0, b=1), Y is always nonpalindromic.

Proof, including the true-center cases:

(A) A length-preserving output is a palindrome iff every raw column sum is <=9. In low-to-high order let q_i=q_(w-1-i) be the symmetric raw columns and c_i the incoming binary carries; c_0=c_w=0. Equality of mirrored emitted digits implies c_i=c_(w-1-i), since the two binary carries cannot differ by a nonzero multiple of ten. Identical q and incoming carries imply c_(i+1)=c_(w-i). Thus c_1=c_w=0 and c_(i+1)=c_(i-1) for interior indices, giving all carries zero. Conversely raw sums <=9 imply all carries zero and a symmetric output. This applies with the doubled actual center when odd.

(B) For an even-width source U V of width 2m, put S=V+R(U), a=floor(S/p), L=S mod p and H0=U+R(V)+a. If the output grows, it has true center d=H0 mod 10, high half floor(H0/10), low half L. Their difference is 2a-d (mod 9). If the inner raw pair q>=10 then a=1 and d=(q+1) mod 10. Thus growth can yield a palindrome only if q=11; flat output cannot be a palindrome by (A). In particular q in {10,12,13,14,15,16,17,18} is an unconditional one-step safety guard.

(C) For an odd-width source U e V with actual central digit e>=5, define S,a,L as above, h=floor((2e+a)/10)=1, z=(2e+a) mod 10 and H0=U+R(V)+h. A flat output cannot be palindromic by (A). If it grows, its two actual halves are H0 and zp+L; their difference is a+h-z = 11-2e (mod 9). For e=5,...,9 these residues are nonzero. Therefore such an odd source always yields a nonpalindrome.

(D) At flat exact contact W=H 98 T, its inner pair has q=17, so (B) proves Y safe. If Y is flat, its new inner raw sum is (7+a0)+8=15+a0 for the incoming low carry a0 in {0,1}; if Y grows, its true center is 8. By (B) or (C) the next output is also safe. At flat overshoot W=H 8 T, (C) proves Y safe.

(E) At growing exact contact W starts with 1. A further growth output starts with 1 and ends with the outer raw sum of W modulo 10. That sum is at most 10 and must be at least 9 for growth. Its residue modulo ten cannot be 1. Therefore a growth output is not a palindrome. A flat output is palindromic exactly in the carry-free case (A). Conversely all raw sums <=9 force flat growth bit zero and a palindrome. This proves the iff including all carry branches.

The final guard is not vacuous and the cap residue invariant alone does not imply it. For example 15949 -> 110900 -> 119911 and 20909 -> 111811 -> 229922 are growing contacts followed by palindromes in the nonborrow and borrow regimes respectively. Both initial cap differences are 2 mod 9, but these examples are not asserted reachable from X_s.

## Consequence for the existence construction

Every positive-time stock epoch is now safe at arbitrary rank, including the zero-stock face. A putative closed contact-renewal family need only check its stock-free bridges and the birth states: at a growing contact the first postcontact step is safe iff its folded row contains a raw sum >=10. Flat contact gives a guaranteed one-step safe bridge, or two for exact exhaustion. If a safe birth reenters a centered-nine stock, all strictly positive steps to its next contact are automatically safe again. Iterating an actual closed collection of such epochs and safe bridges from a nonpalindromic finite seed would prove the original IsLychrel. No closed reachable collection or rank-increasing return has yet been found. This eliminates the prior separate unbounded precontact safety obligation, but not the renewal obligation. In particular the previously specified immediate return to X_(2r) has contact folded row [8,10,4,9^r;even], which satisfies the new exact guard automatically. The remaining issue is reachability of that row at contact, or a safe multi-clock return to another family.

## Verification

audit.py at commit 99f60bac1a8bd2cff1250d8d2b3c14a51e6477a5 was executed as the identical local Python source. Output:
    {'cap residue': 899999, 'contacts': 916541, 'safe': 893561, 'flat exact extra safe': 210546, 'pal': 22980}
    counterexamples to unconditional postcontact safety: {0: (15949, 110900, 119911), 1: (20909, 111811, 229922)}

These are exhaustive cap-width 1,2,3 controls, not the justification of the unrestricted theorem. They use literal original integer reverse-and-add for contact and postcontact states. Lean/lake unavailable in local environment; no new Lean result or axioms asserted, no definition changes. Serotine not used to avoid displacing agents.

Next decisive obligation: construct a reachable closed family of stock birth -> contact -> safe birth maps, using the now automatic epoch safety and exact growing-contact guard; in particular prove or refute the fixed-cap master's entry into the required immediate-return folded row by an unbounded argument. Do not repeat finite contact scans in lieu of that closure. DecimalLychrelExistence remains open.

## Independently verified original Lean guard

The existing `X07GuardBridge.step_nonpal_of_mirrored_nines` in `lean/P196/RepunitQuotients/GuardedArithmetic/Complement.lean` already proves that any actual mirrored pair of nines (including an odd self-center) forbids the next palindrome. Thus each nonempty centered-nine epoch source has a safe next step, including its contact output. The existing `DecimalDigits.step_palindrome_iff` in the original `LychrelDigitSums.lean` also gives the one-step even-high, odd-high, and leading-1 contact guards above. These are not new Lean claims.

New: [CenteredHighPairSafety.lean](CenteredHighPairSafety.lean), exact blob `2264c4fab16e08e7053c2c7cbb128baba5421072`, proves the stronger general two-step safety guard `even_high_center_two_safe` and its canonical-numeral adapter `canonical_even_high_center_two_safe`: every actual even-width source with central mirrored raw sum at least 16 has two strictly positive successive nonpalindromic outputs. This includes the flat exact contact's raw 17. The original carry equations give the two emitted central digits at least 6 and 7. The actual flat successor has central raw sum at least 13, while the growing successor has a genuine self-center with raw sum at least 14. Both are excluded by the already existing palindrome criterion.

The exact source passed strict Lean 4.19.0 and independent official `lean4checker` on both public endpoints, importing original `P196.Foundations.LychrelDigitSums` (blob `8a865176625283648a8a20dd2411ed77670eb0a2`), with only `propext`, `Classical.choice`, and `Quot.sound`. This independently verified local guard does not certify the whole paper master table, an epoch renewal, or any finite Lychrel seed. The master cap/contact equations and unrestricted epoch induction above remain paper arguments.
