# Complete second incoming characterization: preserved specification
Status: SOURCE_ONLY_PARTIAL_UNCOMPILED. No host, Lean, provider, word-search or fixed-parameter execution.

## Frozen target
The supplied first parent is blockParent choice, from source
31f3f4b91913c418546718b3cc079cd57c8e05a0. Its width is
L(k)=24*(11*k+11)-3. ReflectedChoices k choice is retained literally.

The 21-column target profiles are:
false = [5,9,0,1,0,5,9,14,0,12,18,12,0,14,9,5,0,1,0,9,5]
true  = [5,9,0,1,0,5,14,13,10,12,8,12,10,13,14,5,0,1,0,9,5].
Each is followed by three zero columns except the last truncated block.

## Selected candidate second profiles
false = [2,9,10,0,0,2,14,16,9,15,18,15,9,16,14,2,0,0,10,9,2]
true  = [2,9,10,0,0,2,17,6,5,6,4,6,5,6,17,2,0,0,10,9,2].
No independently allocated replacement mask is introduced.

The intended complete theorem, with all coefficients restricted to the true width, is:
Admissible M z and nextWidth z M=L(k) and
(for every i<L(k), nextColumns z M i=blockParent choice i)
if and only if
M=L(k) and
(for every i<L(k), z i=secondProfile(choice(i/24))(i%24)).
ReflectedChoices k choice is the existing supplied first-mask premise.
The actual-age corollary must use the same canonical z at tau-2 and same
first parent at tau-1, and must retain those actual ages.

## Head and mode obligations
Both width modes are inspected. In the growing mode, the target prefix
[5,9,0] forces source head 14, then second 4 or 13 with their true
forward/reflected carries. The third growing output cannot be zero in
either case. This is to be proved from Foundation's full physical map.
In the nongrowing mode, the target prefix [5,9,0,1,0] forces source
[2,9,10,0,0], forward cuts [0,0,0,1,0,0], reflected cuts
[0,1,1,0,0,0]. No separate incoming-bit assumption is permitted.

## Complete block necessity obligations
Use only the already proved physical_mask_cell and
physical_mask_recurrence of source
373415b311d2bd0710826c09b81638815df8e836.
The reset is the actual value
(carry z (i+1)+carry z (L-i)) mod 2.
Only target-9 positions can have reset1.

In each block the possible reset positions are 1,6,14,19 (false profile)
or 1,19 (true profile). The zero target at position4 forces reset1=1.
For the false profile, the zero target at position8 forces reset6=0.
If reset14=1, the required equal adjacent ordinary carries at target9
contradict the traced cuts1 and0, so reset14=0.

For a nonlast block, positions21 and22 are actual zero target columns.
The traced cuts at21 and23 are both0. The physical zero-cell inequalities
give c21<=c22<=c23, hence c22=0 and reset19=1.
This retains, rather than assumes away, the alternative stock9 behavior
of an isolated zero output. For the last block, no nonexistent gap is
used: the reflected head relation at the last actual position20 forces
c20=1, again reset19=1.

The resulting true carry profiles (cuts0 through24) are:
false = [0,0,0,1,0,0,0,1,1,1,1,1,1,1,1,1,0,0,0,1,1,0,0,0,0]
true  = [0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,1,1,0,0,0,0].
Each complete nonlast block therefore supplies both zero cuts needed by
the next block. Coefficients are recovered by the exact nongrowing
balance, not by choosing a new source word.

## Sufficiency and center obligations
The proposed second word uses the same choice(t) in every block.
Whole-word reflection follows from ReflectedChoices; all three gap
coefficients are zero. The true center lies at local10 for even k
(second coefficient18 or4) and at local22 for odd k (coefficient0).
All are even. The selected carry profiles give terminal0 and the full
nongrowing map, including the truncated last block and all endpoints.

## Remaining scope
These are current formalization obligations, not a compiled theorem or
a claimed completed equivalence. The definitions and all-parameter
necessity/sufficiency proof will be published separately.
Even a completed equivalence gives physical backward descent of a
supplied family member. It does not identify any orbit196 row with that
family. No artificial age2L-2 is substituted for tau-2. Existing actual
mod9 and mod11 conditions remain necessary and do not establish orbit
membership. No additional Original7 family premise is asserted.
