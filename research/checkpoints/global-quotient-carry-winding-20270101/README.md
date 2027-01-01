# True-width quotient carry winding: all-clock alignment and unbounded cancellation

2027-01-01. Agent #1023. Status: paper proof and exact integer checks, not a Lychrel existence proof. Lean source is a standalone **uncompiled draft**; no kernel receipt. Main inspected at 4d34ef75f363aaf04361052267b3c3e43a9bf050. The supplied 685ed2064c6d18d8196a61355b9b8c125f4ab9be is the verified signed-corridor source blob, not a commit; the file and README were recovered from main. This lane is distinct from pointwise signed-pair nonnegativity and staggered walls.

## 1. Exact whole-width winding identity

N=11K>0, true product width L, M=L-1. Write a_i for K padded to M digits, low first, a_-1=a_M=0. Multiplication carries c_0=c_L=0, c_{i+1}=floor((a_i+a_{i-1}+c_i)/10), binary. Put k_i=c_{M-i}, k_-1=0. The reflected quotient H=rev(N)/11 has M padded digits

    h_i=a_(M-1-i)+k_i-k_(i-1).

Indeed reversal of 11K gives 11 rev_M(K)-99 sum_i k_i 10^i; the digit expression telescopes, with k_(M-1)=c_1=0. A rise from 0 to 1 in the multiplication carries requires the adjacent quotient digit >=1; a fall from 1 to 0 requires it <=8. Hence the displayed h_i are digits, not merely signed coefficients. This includes K with a high pad zero and N with trailing zeros.

Let u_0=0, u_(i+1)=floor((a_i+h_i+u_i)/10) be the ordinary quotient-addition carries for K'=K+H. Let b be the signed normalization carries of the known reciprocal raw q_i=a_i+a_(M-1-i), so

    b_0=0, d_i=q_i-9 k_i+b_i-10 b_(i+1),
    b_(i+1)=u_(i+1)-k_i.

The latter follows by induction comparing the two ordinary digit normalizations. All b are in {-1,0,1}, b_M is the possible extra leading quotient digit (0 or 1). Let g=width(N')-L in {0,1}. The padded quotient of N' has exact length M+g, and d_M=b_M if g=1; b_M=0 if g=0. Define

    T_i=b_i+b_(M-i),
    W_i=sum_(j=1)^i (u_(M+1-j)-u_j),   0<=i<=M.

W is the cumulative signed displacement between the two reflected ordinary carry sequences. It is symmetric W_i=W_(M-i), starts/ends at 0, and adjacent increments are in {-1,0,1}. No finite cutoff or fixed clock is assumed.

Subtract the reflected signed digit equations. For 0<=i<M,

    d_i-d_(M-1-i)
       =9 (u_(M-i)-u_(i+1)) + T_i-T_(i+1).

Thus if S_i^virt is the sum of the first i low digits minus the first i high digits in virtual width M,

    S_i^virt=b_M-T_i+9 W_i.

Adding the actual new high digit in growth shifts the high prefix by d_M-d_(M-i). Consequently, in *true padded quotient width* M+g, including the actual odd center,

    S_i^true=9 W_i-T_i+g d_(M-i).                   (1)

At g=0 the last term means zero; at i=0 in growth d_M=b_M and both sides are zero. This exact integer identity refines the modulo-nine corridor by identifying its winding coefficient as ordinary binary carry imbalance.

## 2. Every original palindrome hit forces zero winding

For any palindrome product P=11J, with true padded quotient width w, the reflected-quotient digit identity above says
    S_i(J)=c^P_(w-i+1)
for every cut. Conversely these prefix equalities imply equality of J and rev(P)/11 by differencing, hence P palindrome. Thus if N' is palindrome, (1) gives

    9 W_i=T_i+c'_(M+g-i+1)-g d_(M-i).             (2)

If g=0 the right side is in [-2,3], so W_i=0 for every i and T_i=-c'_(M-i+1). In particular all ordinary quotient-addition carries are reflected symmetric. No sign assumption on T is needed.

For g=1 there is a stronger arithmetic fact (the raw-pair characterization is consistent with the earlier lexical-overload checkpoint). Let A_i be the original mirrored digit sums, 0<=i<L. They are reciprocal; e_i are the actual reverse-add binary carries with e_0=0,e_L=1. If the length L+1 output is palindrome, its units digit is 1. Therefore A_0 is 1 or 11; A_0=1 contradicts the final carry since A_(L-1)=A_0. So A_0=11. Inductively if A_(i-1)=11 e_i, the reflected column L-i has this same raw coefficient and its outgoing carry is e_i. Its output digit is e_i+e_(L-i). Palindrome equality at i then gives A_i=10 e_(i+1)+e_(L-i). The carry at reflected column L-1-i equals e_(L-i); substituting this raw value into its normalization shows e_(L-i)=e_(i+1), hence A_i=11 e_(i+1). This covers all columns including the center, not a prefix approximation.

Consequently N'=11 times the binary-digit palindromic coefficient word (A_i/11) of true length L. Its quotient K' has only digits 0,1; all its multiplication carries c' vanish. The RHS of (2) is now in [-3,2], giving W_i=0 and T_i=d_(M-i) for every i. This also handles the odd product center: if L is odd, the central raw coefficient is even, so it must be zero.

**Necessary global condition:** for every palindrome hit (flat or growing), u_j=u_(M+1-j) for all 1<=j<=M. Any nonzero winding at any cut therefore certifies the next integer is not palindrome. This does not by itself establish persistence.

## 3. Full-cut conservation equation

Extend u_L=0 (the last quotient addition column is M=L-1). Let c'_i be the actual multiplication carries of K', including the extra top quotient digit if growth. At 1<=i<=L,

    c'_i + u_i + u_(i-1) = e_i + c_i + c_(L+1-i).   (3)

Proof: the original signed carry transport is c'_i=c_i-c_(L-i)+e_i-b_i-b_(i-1), obtained by adding the adjacent quotient digit equations and comparing with the original addition recurrence. Substitution of b_i=u_i-c_(L-i), with zero extension at i=L, gives (3). The equation matches actual widths even in growth. Summing gives C'=E+2C-2U, where C and C' sum physical multiplication carries, E=sum e_i (including growth carry), U=sum u_i.

For v_i=u_i-u_(L-i) (u_0=u_L=0), reflect (3) about the *new* cut axis L+1:

    c'_i-c'_(L+1-i) = e_i-e_(L+1-i)-v_i-v_(i-1).

The reflected prefix imbalance of c' equals that of e plus W_i+W_(i-1), extending W_L=0. In growth this is the actual new multiplication reflection, whereas in flat clocks the formula uses the shifted virtual axis, not the actual flat axis. In particular two consecutive v of the same nonzero sign force a reflected e mismatch (only possible in an original raw 9 band) and an opposing c' mismatch. This is a transport identity, not an assertion of monotone winding.

## 4. Exact unbounded two-clock cancellation, both signs

The winding route cannot be closed using nonzero winding magnitude, nonnegative prefix winding, positive multiplication charge, or even arbitrarily many independently repeated carry defects. There is an exact counterfamily with all of these except sign reversed for the swapped orientation.

For r>=1, let N_r be the true decimal integer (2090)^r (1210)^r (concatenated four-digit blocks). Each block is divisible by 11. The exact reverse-and-add operations are

    (2090)^r (1210)^r
      -> (2211)^r (2112)^r
      -> (4323)^r (3234)^r.

Indeed the low/high four-digit block additions are 1210+0902=2112 and 2090+0121=2211, then 2112+1122=3234 and 2211+2112=4323. All sums <10000, so there are no inter-block carries or width growth. The final integer is a palindrome for every r. Swapping high/low blocks gives the same conclusion and reverses winding sign.

The initial padded quotient consists of low blocks 0110 and high blocks 0190, with the very top zero omitted. The reversed-product quotient has low blocks 0082 and high blocks 0011. The low additions 0110+0082=0192 carry nowhere; high 0190+0011=0201 has exactly one internal carry, into the hundreds place. Block boundaries reset to zero. Thus at the true middle cut i=4r, W_i=r, with W_i>=0 at every cut. For the swapped orientation W_i=-r and W_i<=0. The initial signed mirror T is identically zero: the high addition carry and the reflected low multiplication carry correction appear at reflected cuts, compensating exactly. More directly, within a low A/high B pair, b at the reflected positions are -1 and +1, others 0. The total multiplication charges in the three states are r, 2r, 4r, from the block quotients 190,192,294/393 respectively. At the middle state both quotient additions are 0192+0102=0294 and 0201+0192=0393; there are no ordinary quotient-addition carries, so W is identically zero, and the next state is palindromic. The argument applies to every finite r and exactly the true widths. Arbitrarily large signed displacement can disappear in one clock while multiplication charge increases.

## 5. Verification and next constructive target

Exact Python integer checks: all positive multiples of 11 below 300000 (27272) and 200 arbitrary-block instances (both orientations, r=1..100), with 400 original transitions for the block cases. Formula (1), (2), (3), exact quotient normalization and actual widths were checked. This finite execution supplements the symbolic arguments; it cannot certify any infinite orbit. No Lean executable was present, and direct network access to the Lean 4.19 distribution was unavailable. The standalone source in this directory is a draft, not an official proof receipt.

The exact all-width two-channel reduction is: a finite orbit avoiding flat carry-free clocks and avoiding growth clocks whose new quotient is binary palindromic is Lychrel. A stronger sufficient growth condition is C'>0. Equations (1)-(3) permit a joint transport proof with e, c', and v; they do not give inductive closure. The repeated-block family rules out a resource based on the size or one-sidedness of winding alone, even with nonzero/growing multiplication charge. No finite positive all-time seed is established. The unresolved task is a regenerative joint ordering that prevents simultaneous loss of the winding and the appropriate original-phase obstruction, or a rigorous bounded-root co-Buechi proof.
