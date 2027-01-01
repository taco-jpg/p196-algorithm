# Alternating-polarity P53 contact and variable-time collective release

Status: exact original decimal carry calculation with an independently executable finite certificate and the loop-insertion argument below. Not Lean-compiled, not an existence proof.

## Source and notation

Use outside-in pair sums q, and c = twice the true center digit (None for even width). A is the exact 52-entry phase-1 P53 wall of P53NeutralSplitRelay; B=reverse(complement(A)), D=complement(A), E=complement(B), where complement replaces x by 18-x. Let n>=2. The alternating word S(n;u_1,...,u_n;v;z) begins with A, then n stocks 9^(u_i), alternately followed by B and E. Between stock i and i+1 put B 18^v D if i is odd, E 0^v A if i is even (i.e. the first wall is already the wall following stock i). After the last B or E append 18^z if n is odd, 0^z if n is even. The true center c is 18 or 0 respectively. Initial leading digit can be chosen min(9,q_0)>0, and each mirrored pair split as min(9,q_i), max(0,q_i-9). Thus these are actual finite positive decimal seeds.

Both polarities are physical: at phase 1 the first nine stock has low/high carry 0/1, the second 1/0, and so on. Complemented walls do not need an intervening C3. The two conjugate separator types are high and zero.

## Exact timer and simultaneous release

For arbitrary n>=2, all u_i,z>=200 and v>=12,

  S(n;u_i;v;z) --24--> S(n;u_i+6;v-6;z-3).

The same is true for v=6 (with v'=0). The 24-clock calendar is (FFFG)^6, true center returns, and every row is safe. This is a decreasing timer, not a nonnegative recurrent increment. Thus for arbitrary k>=0 and z>=200+3k, starting with v=6k, apply it k times to reach v=0. (Each intermediate z>=200.)

From v=0 there are exactly 122 further clocks (FFFG repeated 30 times, then FF). Every row through the endpoint has an odd pair sum and hence cannot be a palindrome. In the endpoint all n nine stocks still occupy disjoint stock positions; first becomes 18, last becomes 18 for n even or 0 for n odd, all n-2 interior stocks remain 9. The new canonical stock exponents are u_1+28, u_i+26 for interior i, u_n+28, and z-15 terminal. The new fixed walls have lengths 52, 78 repeated n-1 times, and 52; no terminal collar. True center is unchanged. The first and last walls have charges 6 and (6 for n even or 3 for n odd). For n=2 the middle wall has charge 6. For n>=3 the internal wall charges are 7, then alternating 1/8 for n-3 walls, then 7 if n even or 2 if n odd. These are modulo 9.

Combining the timer and release gives, in 24k+122 actual clocks, endpoint exponents u_1+6k+28, u_i+6k+26, u_n+6k+28, z-3k-15. All are nonnegative under stated assumptions; k and the nine stock exponents are independent. No claim of a finite root as k grows: the initial word grows too.

## Why the certificate is all-parameter rather than a width sample

For each input q_i use low carry l_i, high outward carry h_i, next l_(i+1), h_(i+1). The two actual output digits are a=(q_i+l_i)%10 and b=(q_i+h_(i+1))%10, with outgoing carry equations l_(i+1)=floor((q_i+l_i)/10), h_i=floor((q_i+h_(i+1))/10). Flat output pair sum a+b. Growth output pair sum a+p_i, where p_i is preceding high output digit (initial p_0=1, next p_(i+1)=b). The terminal is computed by the complete decimal addition, not approximated by an infinite flank.

A marked column with identical incoming and outgoing full state (l,h,p) may be repeated arbitrarily: its output sum repeats by the same multiplicity and the terminal state remains exact. If this equality is checked on each row of a finite trajectory at the same marked column, the entire trajectory lifts by induction, since every ordinary column produces exactly one output column; extra terminal columns occur only after all source columns. The certificate marks every nine stock and the terminal stock for all three cases. For v=12 it also marks each separator and verifies the corresponding endpoint stock positions, extending to all v>=12 simultaneously. The v=6 case requires no separator insertion.

Likewise an entire block between equal full states is repeatable, and if equal states are checked at fixed block boundaries on each clock, the repeated block lifts through the entire trajectory. For n=5 and n=6 the certificate finds the two-island tile between equal-offset positions in interior stocks 2 and 4 (one-indexed); verifies two nine-stock markers and, in the v=12 case, two separator markers in that tile; then checks the exact base row agreement with the n+2 construction. Repeating this tile covers all odd n>=5 and even n>=6; separate n=2,3,4 certificates cover the remaining cases. Each copy's marked nine columns can receive independent multiplicities, because it is a separate loop with identical state at both boundaries. Thus no fixed cap on n or u_i is used. Repeating a block leaves all base odd witnesses, so safety lifts.

Reproduction: python3 alternating-polarity-contact.py. The Python checks use integer addition and the exact low/high carry equations. They are not the original Lean CompleteStep checker; a native Lean 4.19 proof of the finite checks and a repeated-Walk induction remains required.

## Remaining renewal issue

The alternating contact removes the need for the neutral C3 between the two conjugate islands and provides genuine long-stock release. It does NOT regenerate the phase-1 source: the outer nine becomes high, changing the exterior, and the final fixed walls differ. The last stock conversion can be chosen by island count parity; interior nines survive the simultaneous contact. The observed later trajectory of the new head has matched high flanks and a growing defect, not the original short P53 head. A useful next target is an interior-only release with an intact outer shield, or an exact recharge from the new extreme-flank caps to the original phase-1 head with new alternating separators. Charge cancellation alone cannot supply either physical recurrence. No decimal Lychrel seed has been established.
