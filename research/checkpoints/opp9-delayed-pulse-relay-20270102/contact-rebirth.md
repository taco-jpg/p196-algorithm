# Actual Opp9 contact and one-cell rebirth in the delayed pulse relay

Original source and calendar: [README.md](README.md), main
480a3715… (large L,M>=120). This is a distinct extension to the
first structurally selected small M, not a continuation past clock45,
a cap scan, or an all-time certificate.

## Exact contact transparency

Write the ordinary folded word outside-in as raw q[i] in 0..18,
with actual ascending input l[i] and descending input h[i+1].
The emitted digits are A[i]=(q[i]+l[i])%10 and
C[i]=(q[i]+h[i+1])%10. The corresponding carry outputs are the
quotients by10. An F output coefficient is A[i]+C[i], and a G
output coefficient is A[i]+C[i-1] (the true leading1 supplies the
outer boundary). All cuts below are strictly away from the true head
and center.

A raw9 transmits each incoming carry bit unchanged; it emits9
for bit0 and0 for bit1. Thus a run of raw9 with opposite carry ports
has F interior9 and G interior9. A strict low tip (raw<=8) resets
either carry to0; strict high (10<=raw<=18) resets to1.

Take two opposite strict tips x,y separated by any number of nines,
possibly **zero**. The bits exiting the tips toward the interval are
opposite, regardless of other input bits. Deleting the entire nine
interval therefore sends exactly the two bits previously transmitted
by it to the opposite tips. This is physical forward AND backward
carry consistency, not independently assigned ports. Consequently
on F the output is unchanged on all retained columns, including both
old tips, and one may delete all old interior nine pairs. On G, if
the shortened interval still has at least one nine, the two edge
emissions stay separate and the shifted reflection takes away exactly
one ordinary gap column before any tip retreat. All inserted/deleted
interior columns remain raw9. In particular shortening a long
opposite interval to one nine commutes with G even if the resulting
two edges are adjacent. This is not a rule for G on an already empty
interval: the two emissions can then merge.

Both changes in length are by even numbers of decimal positions,
so never change the actual center parity or the true growth bit
when the same physical exterior/head is retained. The full folded
map at the center depends on its true literal center and the retained
port bits; these are unchanged by the deletion.

## First forced contact, no new chronology

Use exactly the initial literal center8438, the exterior [10,17,18],
zero stock L, and pulse tail [3,3,0,0,0,1,2,2] from the provider.
Use M=11 for the opposite nine stock: on the existing reference
at t40 the gap is M-10, and at t41 it first reaches M-11.
All previous gaps are >=M-10. Thus the only parameter chosen is
the first-contact threshold from the already supplied reference.
The reference loss is at most11 through t45, and at every input
G through t44 the reference gap is at least M-10. Its two strict
tips remain opposite throughout those inputs.

The deletion argument above now proves **for each L>=120 and
M>=11** through precisely these 45 original clocks, the same
exterior and center patterns with the gap reduced by120-M
relative to the reference M120 (and the corresponding zero
stock increase L-120). At an F with empty gap, the retained
opposite strict tips still transmit the exact bits directly.
For M>120, the same homogeneous-nine insertion shows extension
in the other direction. For L>120, the persistent literal zero
cut at index60 of the reference gives the familiar neutral
two-direction insertion. An odd raw coefficient strictly to the
exterior of the tracked nine interval occurs on every reference
row, including t4 where the witness is index122. The same odd
coefficient persists after deletion/insertion, so **all 46 actual
states are nonpalindromic**, including the ones with no nine gap.

At L120,M11, exact ordinary word patches and true widths are:

| t | head | patch from left tip through right tip | width |
|---|---|---|---|
|40|15|14,9,3|304|
|41|6|4,13|305|
|42|13|10,9,6|305|
|43|4|0,16|306|
|44|8|2,13|306|
|45|17|5,7|306|

These widths increase by2(L-120)+2(M-11) in the enlarged
family, with extra retained nines between the two tips.

At t40 the ascending/descending incoming bits at the tips are
(1,0) for14 and (1,1) for3. Thus the two old transmissions into
the single9 are respectively1 and0. G produces boundary
coefficients 0+4=4, 4+9=13, now adjacent at indices144,145.
At t41 the actual head6 forces F. Its incoming bits are (0,1)
at4 and (0,0) at13; strict opposite contact sends the same two
bits directly. The former left tip emits 4+5=9, while its
previous adjacent exterior raw5 with inputs(0,0) emits10,
and the right tip emits6. This is a genuine new positive
one-cell opposite9 separator at t42, arising from a contact
with no inherited nine between the tips. The two new strict
tips are 10 and6, again opposite. The head13 forces G and
the new boundary coefficients are 0+0=0, 7+9=16, adjacent
at t43. Hence the one-cell rebirth is immediately consumed.
The two remaining actual flat clocks from head4 and8 yield
the contacts (2,13) and (5,7), the latter losing opposite
strict categories altogether. No later clock is asserted.

The contact/rebirth is therefore possible *at the original
physical center and width* (including one odd-center interval),
but does not regenerate the 11 columns consumed over the
published relay. At t45 the long interval has matched-low
ports, not the opposite ones needed by the relay. A further
recurrent method would need to manufacture new nine stock
or a different protective invariant, not repeat this
one-cell rebirth indefinitely.

## Verification and scope

`contact-check.cjs` independently replays the original integer
addition using BigInt, not only the projected carry map. It
checks the existing L120,M120 reference, the selected actual
L120,M11 contact, and one enlarged control L121,M12:
138 literal nonpalindromic rows, 135 original steps, exact
raw deletion, true center parity/digit, width and selected
actual carry ports. The all-parameter extension is the paper
induction above over the fixed, already published 45-clock
path. `DelayedPulseContact.lean` is arithmetic-only local
carry proof source, with strict Lean4.19/kernel replay pending.
It does not kernel-prove the original whole physical adapter.
There is no claim of all-time safety or a decimal Lychrel seed.
