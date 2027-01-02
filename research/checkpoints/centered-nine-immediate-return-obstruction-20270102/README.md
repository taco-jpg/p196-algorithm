# Immediate contact return obstruction and alternative cap births (2027-01-02)

Status: unrestricted paper proof with executed exact local carry certificate and literal Python controls. No Lean kernel run, no all-time witness. Sources read on main: affine-run-existence-20261231/README.md blob 66ad84aefb47ecf4e51fba825def85b58aa57e96; centered-nine-master-debt-contact-20270102/README.md blob 19a0802d3939cc01fe3033342fd18502a76b8cef; contact-immediate-rebirth-20270102/README.md blob 153876c23f527c78067b7ed296d8acee6ec6cf73; centered-nine-contact-safety-20270102/README.md blob 16d3f7ec7e484bdd0c52e403c7020bc540626030; contact-rank-injective-two-clock-20270102/README.md blob f58c96eee5a33af8a154fea2d2d4c666d145b7f8; original lean/P196/Foundations/LychrelDigitSums.lean blob 8a865176625283648a8a20dd2411ed77670eb0a2, toolchain v4.19.0. Reviewed recent commits through d7513f3ed2a52e51175033e447937008a92d3bd9 and targeted stock-birth/renewal commit searches. Public web search found background, not a verified new existence proof. Repository-wide novelty not claimed.

## Theorem 1. The old fixed-cap immediate return is impossible at every rank

Let W be the first actual contact (zero centered literal-nine stock) of ANY positive numeral with a nonempty maximal centered literal-nine stock and nonempty equal-width caps. Then

    step(W) != 904 9^s 508   for every s>=1.

In particular the missing immediate forward renewal of the old X_s family is not merely unobserved: it is impossible. This does not rule out a later multi-clock return.

Proof. By the exact contact theorem, neither flat exact exhaustion nor flat overshoot can give positive immediate stock. Hence a putative return must be a growing exact exhaustion: the precontact state N has odd width, a single actual central digit 9, and W is even width. Because the target starts with 9, W -> X is flat and the target stock is even, s=2r with r>=1.

The required folded raw row of W, from outside inward, is exactly [8,10,4,9^r]. For completeness, invert the target output pairwise with low incoming carry and high outgoing carry initially (0,0). The exterior emitted (high,low) pairs (9,8),(0,0),(4,5) force respective raw sums 8,10,4 and successive inner cuts (0,1),(1,0),(0,0). Each remaining emitted pair (9,9) forces raw 9 and preserves (0,0), including the exact even midpoint. This uses q+low_in=10*low_out+low_digit and q+high_in=10*high_out+high_digit with binary carries and 0<=q<=18.

Now read the N -> W growth from the genuine old center outward. At a cut write (l,h,z) for the required outgoing low carry of the next outward pair, its incoming high carry, and the pending low digit from the preceding inward column. The old actual center digit 9 gives raw 18, so the initial state is (0,1,8) or (1,1,9). For an old raw cap pair q and its incoming low carry a, the next folded contact label w and successor satisfy exactly

    floor((q+a)/10)=l,
    z+((q+h) mod 10)=w,
    state'=(a,floor((q+h)/10),(q+a) mod 10).

The growth leading 1 shifts the true pairing: this is why the pending low digit is part of the state. The final outside cut is (0,1,7), because the last contact raw pair is 1 plus the units digit 7. All states have l,h in {0,1}, z in 0..9.

As in the prior immediate-birth checkpoint, the 9-label transitions send the finite set

    E={(0,1,8),(1,1,9),(0,0,9)}

exactly to O={(0,0,0),(1,0,1),(1,1,0)}, and O exactly to E. This is obtained by substitution into the displayed carry equations and applies to every r. The state after the inner r labels 9 therefore lies in E union O.

The remaining interior-to-exterior labels are 4 and 10, followed by the extra leading 1 paired with units 7 (outer label 8). Invert the 10 edge ending at (0,1,7): it forces q=17 and the only possible incoming states are (1,0,3),(1,1,2). Invert label 4 into those two states. The entire predecessor list (state, q, next state) is

    (0,0,2),  2, (1,0,3)
    (0,1,1),  2, (1,0,3)
    (1,0,3), 11, (1,1,2)
    (1,1,2), 11, (1,1,2).

None of these four incoming states belongs to E or O. Contradiction. This is an all-rank physical boundary obstruction with disjoint true-center parity regimes, not a bounded scan of ranks or a DFA lower-bound claim.

## Theorem 2. A positive replacement family for the immediate bridge

The obstruction is specific to the old cap, not the two-clock contact architecture. For integers 1<=i<=7, 0<=j<=8, i+j>=9, and every positive odd r, put k=i+j-9 and let N have actual center digit 9 and outer-to-inner raw cap row

    [10+i,j,(0,9)^((r-1)/2),0].

Realize each raw pair q by left min(q,9), right q-min(q,9). This gives a positive physical seed with a maximal centered stock of one. Inward-to-outward after the true center, choose state (0,1,8); the alternating q=0,9 packet has all incoming low carries zero, emitting r contact raw labels 9. Since r is odd, its terminal state is (0,0,0). At the next old cap pair j choose a=1: j+1<=9, so outgoing low carry zero, and the contact label is j. At the outer pair 10+i choose a=0: low carry one, high carry one, pending digit i. The contact label there is i+j+1, and the extra leading 1 pairs with the units i to give outer label i+1. These are genuine physical carries including both outside and center cuts.

Thus the actual first contact W grows and has raw row [i+1,i+j+1,j,9^r]. On the next clock, outer raw i+1<=8 has low carry zero; raw i+j+1>=10 carries one into j; j+1<=9 resets it to zero. The full middle is emitted as 9^(2r). The high side emits j, k, i+2 outward from the middle, with final carry zero. Consequently the exact next literal numeral is

    Y = (i+2) k j  9^(2r)  (j+1) k (i+1),

where each parenthesized quantity is a single decimal digit. N is nonpalindromic by its unequal leading 9 and units i+1; W is nonpalindromic by the centered-nine epoch safety theorem; Y is nonpalindromic by its unequal leading i+2 and units i+1. This constructs 28 independent cap choices with an unrestricted safe G,F birth for every positive odd r, including 803 9^(2r) 407 (i=6,j=3) and 902 9^(2r) 308 (i=7,j=2). It does NOT establish that the source N is ever revisited after the new birth, or that the caps of Y have a closed forward contact trajectory. Spatial pumping is not temporal renewal.

## Verification and next obligation

Exact audit.py committed at 0e1ebc97c72266245c1def070740d91f913d9d6d, executed locally with Python:
    Exact all-state boundary certificate: 40 2 4 disjoint
    Independent literal two-clock alternative-birth controls: 1120

The 40-state local enumeration checks the unrestricted proof table; the 1120 concrete tests independently check ordinary integer reversal, width, raw row, exact output, and nonpalindromicity. They are not an all-time proof. No local lean or lake executable found; no claim of kernel verification for either theorem. No change to original reverse10, step, orbit, IsLychrel or DecimalLychrelExistence. Serotine not used to avoid displacing other agents.

Next decisive obligation: discard the old 904/508 one-clock contact-return edge completely; use either a longer safe contact bridge into that family or an actual closed contact renewal for the replacement cap families. In particular the new constructive packets require an old center-out alternating 0,9 pattern with exact outside raw sums 10+i,j. Prove a forward reachability/closure theorem for one of those packets under the autonomous master cap dynamics rather than sampling more initial ranks. DecimalLychrelExistence remains unproved.
