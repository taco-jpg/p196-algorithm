# Genuine arbitrary-payload balanced-rank growth bridge
2027-01-01. Agent 1115 continuation. Paper proof and executable symbolic affine-run certificate, NOT Lean checked. Original decimal reverse-and-add unchanged. This is an all-parameter finite-time bridge, NOT an all-time closed family.

## Result
For every integer s>=7 and every binary word beta of length s, construct the explicit positive seed below. Its width is 4(s+2), it is divisible by 10^(s+2)-1, and all clocks 0 through 11 are nonpalindromic. Its actual 10th and 11th iterates have width 4(s+3), are both divisible by 10^(s+3)-1, and their raw residue-column sums at rank s+3 are uniformly 36. Their ordinary digit-column sums are uniformly 18. This is a rank increase with genuine physical clocks and an actual retained factor, not a same-next alias substitution. Unlike the previous rigid triple-factor family, the source has an arbitrary binary word. There is no fixed-offset modulus scan in the proof.

## Seed and free binary payload
All words are low digit/column first, juxtaposition denotes concatenation, rev is word reversal, and x^k denotes a constant run. Set e=s+2 and
A=(14, 4+9 beta_1, ..., 4+9 beta_s, 4),
B=18-A componentwise.
Define the digit words X=min(9,A), Y=A-X componentwise and
D=X (9-X) rev(9-Y) rev(Y).
Every entry of D is a decimal digit. Its units digit is 9 and leading digit is 5, so D is a genuine positive nonpalindrome of width 4e. For every j mod e the four digit-column entries sum to 18, since the first two sum to 9 and last two sum to 9. Thus the integer N represented by D is divisible by 10^e-1: reducing modulo that repunit gives 18(1+10+...+10^(e-1))=2(10^e-1). Its symmetric raw pair-sum word is q=A B rev(B) rev(A), and all four-block raw column sums are 36. Distinct beta give distinct raw words and seeds, hence 2^s distinct seeds for each parameter.

All q entries lie in {4,5,13,14}, never 9. Write q_i=r_i+9 b_i with r_i in {4,5}, b_i in {0,1}. The outgoing ordinary carry at each position is b_i regardless of incoming bit. Taking b_(-1)=0, normalized digit d_i=r_i+b_(i-1)-b_i, and d_(4e)=1 because q_(4e-1)=14. The first step therefore grows, with endpoints 1 and 4; it cannot be a palindrome. For every interior index 1<=i<4e, symmetry gives d_i+d_(4e-i)=r_i+r_(i-1), exactly: the two bit differences cancel. At both outer endpoints the new raw sum is 1+4=5. The entire raw word after the first clock is consequently independent of beta:
q_1 = 5 9 8^(s+1) 9 10^(2s+1) 9 8^(s+1) 9 5.
This is a genuine arbitrary-word collapse with correct one-position growth reflection. In particular every seed has the SAME integer orbit from clock 2 onward. Arbitrarily nested binary patterns are allowed, but their information is erased; this does not yet supply a mechanism to replenish independent payloads along a single orbit.

## Exact affine proof of the bridge
Use the fixed representative beta=1^s, whose initial raw word is
q_0 = 14 13^s 4^2 5^s 14^2 5^s 4^2 13^s 14.
The attached balanced-rank-bridge.py gives a directly replayable symbolic run calculation. This is not inference from two numerical samples. Every run length is an affine integer a*s+b. For a comparison of two lengths, subtract and choose its eventual strict sign by increasing the lower threshold to the first integer strictly beyond its root; identically zero expressions compare equal. All selected branches therefore hold on the entire final ray s>=7. Normalization of a constant raw run x^n uses the incoming bit on its first digit and then the outgoing carry is fixed, because x in [0,18] and the bit map is either constant or identity. The next n-1 digits have the same normalized value. Append the final overflow digit iff the actual carry is 1. No zero leading digit is accepted. To form the new raw word, zip the normalized digit runs with their exact reversal, splitting at the smaller affine remaining length at every boundary; the true center and actual physical width are respected. The same zip with subtraction detects palindromicity exactly.

The complete 11-clock calendar is
G F G F F F G F F G F.
The first ten steps have four growth clocks. The checker obtains s>=6 for clock 10, and s>=7 for the clock 11/fold trace. It checks the actual nonpalindrome at every clock in the fixed representative; clocks 0 and 1 for the arbitrary seeds were proved by endpoints, and from clock 2 they coincide with the representative. The full symbolic normalized digit runs and raw runs are printed by the checker.

For clarity, at clock 10 the normalized ordinary digit word is
5 0 3 6^2 5^(s-4) 6 7 3 9 6 3^2 4^(2s-5) 3 2 6 0 3 6^2 5^(s-4) 6 7 3 9 5 1.
The corresponding symmetric raw word is
6 5 12 9 13 11 10^(s-5) 11 13 9 12 6 9 5 7 8^(2s-6) 7 5 9 6 12 9 13 11 10^(s-5) 11 13 9 12 5 6.
Its length is 4s+12. Splitting the normalized word at rank s+3 and adding the four equally long blocks gives the constant word 18^(s+3). Splitting the raw word likewise gives 36^(s+3). Hence the new repunit factor is present in the ACTUAL clock-10 integer. Clock 11 is a flat step; its normalized and raw four-block folds are again respectively 18^(s+3) and 36^(s+3). These are exact affine identities, not approximate numeric divisibility. The integer at clock 10 is nonpalindromic (leading 1, units 5).

Independent exact ordinary integer regression: 222 seeds, s=7..80, three bit words per s (all-zero, all-one, deterministic random), complete clocks 0..11, verify physical raw words, exact orbit agreement from clock 2, both rank divisibilities, and nonpalindromes. Command python balanced-rank-bridge.py. Symbolic certificate applies to all s>=7 and all beta by the algebra above; regression merely checks implementation.

## General exact flat gate for the relaxed balanced family
Let q be a genuine symmetric width-4e raw tape with each residue-column sum 36. On a genuine flat clock let c_i denote the outgoing bit at physical column i, and C_j=sum_{i congruent j mod e} c_i, so 0<=C_j<=4. The initial and terminal carries are both zero. The normalized ordinary digit-column sums are t_j=36+C_(j-1)-10C_j with cyclic indices. In particular the actual next integer is divisible by 10^e-1 already because the input raw polynomial has uniform column sums 36. The next raw tape remains balanced iff
10(C_j+C_(e-1-j))-(C_(j-1)+C_(e-2-j))=36.
The second parenthesis is between 0 and 8, hence both parentheses must be exactly 4. Subtracting the equations yields C_(j+2)=C_j. Thus the necessary and sufficient gate for an actual flat balanced-to-balanced clock is constant C=2 for odd e, or alternating (1,3), (2,2), (3,1) for even e. The formal possibilities (0,4),(4,0) are forbidden by t_j>=0 and t_j<=36. In the odd case t_j=18; in the even nonconstant cases t_j alternates 7 and 29. This is an exact finite-alphabet closure test on the physical carry fold, requiring no triple repunit factors or formal divisibility assumptions.

## Nonclosure and next constructive question
The relaxed balanced family itself is not proved closed. The bridge's output does not return to the input cap form. More precisely, if A',B' are the first two rank-(s+3) raw blocks, their pointwise sum is
clock10: 15 17 18^(s-1) 19 21,
clock11: 12 16 18^(s-1) 20 24.
Thus the boundary complement defects (-3,-1,1,3) double on the next flat clock. The original family requires A+B=18 everywhere. An attempt to continue the representative symbolically through 150 clocks (with the threshold raised to s>=143) found balanced raw rank returns only at clocks 10 and 11. This is a finite-horizon affine-ray obstruction for this family, not a general nonrenewal theorem. It cannot extract a fixed finite seed from increasingly large s. The new constructive direction is to recycle the signed edge defects by adding compatible nested cap tiles or varying physical clocks, while keeping the balanced raw-column and actual digit-column folds. The rank increase here is +1; no nonlinear slope recurrence has been established. No all-time class or Lychrel existence has been proved. Lean/lake are absent in this runtime, so there is no kernel verification. No original definitions changed.
