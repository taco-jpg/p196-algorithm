# Arbitrary alternating-stock seam compression

2027-01-01. Paper proof, not kernel-checked. This is a further constructive pivot after the literal/cancelled seam analysis. The transfer uses original physical decimal reverse-and-add and genuine equality of next integers. No all-time renewal is claimed.

## Source and alias

Use the units-first raw pair-sum notation q, physical width L and F/G from the companion README. Let A be any palindromic period of the form

    10, 0^a0, 18^b1, 0^a1, 18^b2, ..., 18^br, 0^ar, 10

where r>=1, b_i>=2, a_0,a_r>=1, and every interior a_i>=2. The run-size lists are reflected so that A is a palindrome. They are otherwise independent; no common run width is required. Let p=|A| and take the true source raw word A^k, k>=2, L=kp. All entries are legal raw sums; a true center if present is even. A positive nonpalindromic integer realizes this raw word: choose the high-side digit min(q,9), the low-side digit q-min(q,9), and half the even central coefficient at an odd center. Actual leading/units are 9/1.

Construct another palindromic period B of exactly the same length by replacing:

    head/tail 10                -> 11
    initial zero run 0^a        -> 0^(a-1),10
    final zero run 0^a          -> 10,0^(a-1)
    interior zero run 0^a       -> 10,0^(a-2),10
    high run 18^b               -> 8,18^(b-2),8.

The same width L and true center are legal (the only odd coefficients of B are its reflected boundary 11s). Let N_A, N_B be any actual positive realizations of A^k,B^k.

**Exact statement:** writing R for ordinary reversal and S(n)=n+R(n),

    S(S(N_A)) = S(N_B).

The first physical step from N_A is G, the second F. The step from N_B is G. In particular the actual value S(N_A) of width L+1 has a true width L same-next representative N_B. This is a one-clock time skew and actual numerical coalescence, not a padded word or an altered recurrence.

## Proof by actual normalization

Let E be the periodic output digits of A, using the periodic binary carry. At the period seam the carry is 1 (the preceding coefficient is 10). E_0=1, E_(p-1)=0 since the final 10 follows a zero run. Every zero run begins with digit 1 (carry from preceding high), then zeros; every 18 run begins with 8 (incoming 0), then nines. The actual width-L G from A^k starts with carry 0 instead, so only its units digit differs from E: it is 0 instead of 1. The extra actual leading digit is 1.

The next raw word has period pattern P_i=E_i+E_(-i) (indices modulo p), except that its two physical endpoints, at 0 and L, are 1 instead of P_0=2. In particular P_1=P_(-1)=1. For each high run of A of length b, P over that run and the first subsequent zero is

    9,18^(b-1),9.

Indeed the first 18 digit 8 pairs with the reflected first zero digit 1, each interior pairs 9 with 9, and the first subsequent zero digit 1 pairs with the reflected first high digit 8. For an interior zero run, only its first column is the preceding 9; all its other P entries are zero. For the initial zero run P begins with 1 and then zeros, and for the final zero run its first entry is the preceding 9 and its remaining entries zero. These claims use the palindrome reflection of A and the physical G shift by one.

Normalize P periodically to D. Since P_(p-1)=1, its carry at 0 is zero and D_0=2. On the actual finite next raw word the altered endpoints 1 are low and do not affect subsequent carries. Its next step is F (last raw 1), and its actual output digits are D_i at 1<=i<L, with both endpoints 1 instead of D_0=2.

It remains to show that the periodic normalized digits of B are exactly D. The head 11 with incoming periodic carry 1 outputs 2 and retains carry 1. On the initial transformed zero run, the first output is 1, the rest zero, and the outgoing carry is 1; for a=1 the lone 10 gives this directly. For a>=2 the first zero clears the carry and the last 10 restores it. Each transformed high run

    8,18^(b-2),8

with incoming 1 outputs 9,8,9^(b-2), with outgoing 0, including the b=2 case 8,8 -> 9,8. This equals D on the high run: P there is 9,18^(b-1), with incoming 0 and a carry generated at the first 18. Each following transformed interior zero run

    10,0^(a-2),10

with incoming 0 outputs 0,1,0^(a-2), with outgoing 1. For a=2 the two 10s output 0,1 directly. This is D on the zero run: P there is 9,0^(a-1), entering with 1 from the high run, so its first 9 outputs 0, the following zero outputs 1 and clears the carry, and the rest output zero. On the final transformed zero run 10,0^(a-1), the same calculation gives the initial 0 followed by 1 and zeros if a>=2, with carry 0 to the final head 11. If a=1, the single 10 outputs 0 with outgoing 1. Hence the last 11 outputs 1 or 2 respectively, agreeing with D at P_(p-1)=1 according as its incoming carry is 0 or 1. This closes the periodic carry with 1 at index 0 and proves D agrees everywhere.

In the true width-L addition of B^k, the initial carry is 0, not the periodic 1. The first 11 synchronizes immediately; its units digit is 1 instead of D_0=2, and all remaining original digits equal D. The final 11 forces true growth, so the extra leading digit is 1. These are exactly the digits of the actual F output from the width-L+1 raw word above. The claimed equality is equality of canonical positive integers, including both endpoints and all interior carries.

## Safety and renewal status

N_A can be chosen nonpalindromic as above. Its actual G output has leading 1 and units 0, so is nonpalindromic. Its following F has at least one raw 18 because each b>=2, so the common next is nonpalindromic by the exact F carry criterion. N_B also admits a nonpalindromic realization. Thus every clock asserted safe is actually safe.

This produces a variable-number-of-stocks transfer without a bounded cap search. It transforms both orientations of every internal interface simultaneously, preserving true period size and compressing the actual next width by one at the same-next alias. The price is explicit: each interior pure zero or eighteen stock loses two units to its new guards, and each external zero stock loses one. It does not yet map B back to an A species with replenished independent stocks. Repeating the alias alone cannot help, because it leaves the subsequent integer unchanged. The fixed-period growth obstruction in README remains applicable to actual orbit words, not to arbitrary aliases.

The next constructive target is a forward physical macro after the B species that moves guards through the remaining stocks and gives a new coalescent A-type source with larger genuine rank (or a different nonperiodic regenerating family). The calculation here supplies its exact incoming interface; no such return has been proved.
