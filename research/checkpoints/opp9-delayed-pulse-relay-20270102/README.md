# Opp9 delayed pulse relay and forced post-double-growth head

2027-01-02 Pacific. Read original stack-head-budget README/recovery.py, normalized-center-return and six-column exclusion. Compared 31bd57d5879d1b4c2c61725e0e84584c292c9fc1 with main (79 later commits returned, no per-file list); inspected recent commit messages, including strict GF center/seam and reduced-ray work. Distinct targeted continuation of the concrete 8438 center family, not a generic cap census. No existence proof.

## Exact two-column head gate (paper proof)

For any actual integer of at least four digits, suppose the genuine head has consecutive values 4,9,10,1. The clocks must be FGG. The next head is necessarily 2, never 3.

Let q be the second folded pair before the first F and r its incoming descending carry, both physical. Because the head changes 4 to 9, its incoming carry is 1, hence q+r>=10. Its outgoing ascending carry from head 4 is zero. The new second coefficient is a=q mod 10+(q+r) mod 10. Since q<=18, r<=1, the condition q+r>=10 implies a<=17: q=9 forces r=1 and gives 9, and q>=10 gives at most 17. To grow from head 9 to 10, a+s>=10 for its actual descending input s, so a>=9. The descending digit emitted by head 9 is zero, and its ascending carry is zero. Thus the next second coefficient b=a mod 10 is either 9 or in 0..7. At head 10, the ascending carry is 1 and the head's descending emitted digit is its incoming carry (b+t)/10. The next second coefficient is c=(b+1) mod 10+(b+t)/10, where t is its actual descending input. If b<=7 then c<=8; if b=9 then c<=1. At head 1, therefore c+u<=9 for every physical descending input u, giving head 2 on the inevitable F. This is independent of the true center, stock, and arbitrary inner carries. The two columns exist throughout, by monotone decimal width.

As an application, the two targeted longer controlled 8438 return calendars
- GFGFGGFFFGFGFFGFGFFFGFFFGF
- GFGFGGFFFGFGFFGFGFFGGFFFGGF

from head 15 have respectively 17 and 2 scalar head histories. Each begins 15,6,13,4,9,10,1,3, contradicting the gate. The finite scalar history recurrence in audit.py checks this exactly. No assertion about other calendars or infinite orbits.

## Concrete nonlinear relay

Instead of forcing a third 8438 return, follow the genuine calendar of the earlier head source. Use folded exterior [10,17,18] ++ 0^L ++ T ++ 9^M and literal central substring 8438, where L,M>=120. Split each q into high max(0,q-9), low q-high, and form the positive integer from highs, literal center, reversed lows. Three choices of T:
- [1,2,2]: opposite-port separation first fails at t=21.
- [3,0,0,0,1,2,2]: first fails at t=28.
- [3,3,0,0,0,1,2,2]: first fails at t=45.

The initial head is unchanged; two separated pulses in the prior stock modify the actual front, not the calendar. In particular the first pulse changes the t20 tip from 0 to 8, making its F output at t21 equal to 18 rather than 1. This matches the true central orientation flip. The second pulse modifies the later t28 tip from 7 to 14, again preserving opposite ports. The pulses were found by targeted single-coefficient insertions behind the inherited tail, not a generic cap enumeration.

For the last family, the actual physical trace includes (time,head,left tip,right tip,left displacement,right displacement,true central width):
    12 15 4 16 2 2 4
    21 15 18 0 5 3 6
    28 16 14 4 8 3 9
    44 8 2 13 14 3 16
    45 17 5 7 14 3 16
The true calendar through t45 is GFFFGFGFFFGFGFGFFGFGFGFGFFGFGFGFGFFGFFGFGFGFF.

The reference L=M=120 trace is an exact original integer computation. For arbitrary larger L,M use the homogeneous-block insertion identity: in a strict zero block, both carries reset to zero, so inserting one zero at an interior cut inserts exactly one zero folded pair in F and G (the G predecessor term is also zero). In the opposite-port nine gap, the incoming ascending and descending bits are complementary and remain unchanged across every nine. The emitted ascending and descending digits are 0 and 9 in some order. Inserting one nine at an interior cut inserts exactly one nine folded pair in F and G (both neighboring inputs in the interior are nine). The unchanged carry interfaces ensure the rest of the folded output and genuine center are unchanged except for shifted indices. The reference audit explicitly checks surviving zero interior q[50:L-45] and nine interior q[mid-5:mid+6] at each stage. Hence the insertion identity inducts through all 45 transitions, with the nine gap opposite at their inputs; initial outer pair 17 is odd, and later rows contain unequal mirror digits from the prior opposite-port gap. The physical width stays even/odd as appropriate because insertion adds two decimal digits. This proves the stated finite family identity for all L,M>=120 by an exact reference computation and an insertion argument, not an inference of infinite safety.

## Remaining obstruction

The relay is not a replenishing cycle: at t44 the central width is 16, left displacement +14, right displacement +3, giving net gap loss 11. At t45 both strict tips are low. An infinite train of separated zero-guard pulses cannot simply be assumed realizable in a finite seed. Need a self-generated pulse source or a nonlinear contact relay with nondecreasing gap budget, not just a longer finite prefix.

## Verification

Local Python audit: 243 positive seeds, 7614 literal decimal transitions, 7857 nonpalindromic rows, 72 exact scalar carry assignments for the gate. Paper proof of the unconditional head gate; computer-assisted paper finite family extension. HeadGate.lean is an uncompiled scalar proof draft using the original folded definition import. Neither Lean 4.19 nor lake was available in this environment. No Lean kernel verification in this run. Serotine join returned AGENT_LIMIT. No Work/Codex or changed definitions; no existence proof.
