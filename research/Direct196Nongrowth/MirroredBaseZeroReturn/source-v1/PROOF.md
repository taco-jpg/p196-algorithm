# Guarded matched-base-zero pair

Status: complete source; independent review 和 native verification pending.

## Contract

The public31-argument contract is the guarded base2 contract with
only its incoming A base changed from2 to0. The existing first-U9
guard 和 two-column room k+2<A remain explicit.

The result retains the entire base-zero incoming conclusion 和 the
entire physical_eight_seventeen_nine_pair conclusion. The latter
already supplies the second U/T/R/Q=9 point, both E8/E17 alternatives,
every carry field, 和 every actual E growth/balance identity.

Set p=k+1, q=p+1. Let beta=A-back(p), gamma=A-back(q),
delta=A-back(q+1), 和 low=A-low(q+1).
The actual A transport at q is retained:

a_q + A-low(q) + a_p + gamma
  = e_q + 10*beta + 10*low.

## First E1 branch

The complete base-zero result gives a_p=1+9*beta 和
A-low(q)=beta. Reuse the existing regular incoming transport at base1:

a_q + gamma + 1 = e_q + 10*low.

Its existing range lemma gives e_q≤11. The retained pair's E8/E17
cover therefore selects E8. Reuse incoming_a_base at offset7:

a_q=7+9*gamma, low=gamma.

Both terminal E cuts are zero.

## First E10 branch

The complete base-zero boundary gives
a_p=9, beta=1, A-low(q)=0, old A-back(k)=0,
和 gamma=1. The last fact is the retained actual inner carry,
not a new arbitrary bit.

The actual column balance becomes

a_q + gamma = (e_q+1) + 10*low,

with low=a_q/10. Apply the unchanged scalar regular_e_bounds at
base0 to the value e_q+1, using the actual low input0.
This gives e_q+1≤10, so the pair again selects E8.

The existing nine_base_cases now has

a_q + gamma = 9 + 10*low.

Its A9 alternative has gamma=0 和 contradicts the retained gamma=1.
The remaining result is a_q=18, gamma=1, low=1.
Both terminal E cuts are zero.

## Complete terminal alternatives

| First E | First A frame | Terminal E | Terminal A frame |
| --- | --- | --- | --- |
| 1 | A-base1, matched low/back | 8, both cuts0 | A-base7, matched low/back |
| 10 | A9/back1/low0/oldback0/inner1 | 8, both cuts0 | A18/back1/low1, hence matched base9 |

No second-U9 premise is introduced. No future room or later current-Q9
guard is derived. The terminal states can supply a later regular-base
endpoint only after that endpoint's own exact guards are established.

Twelve prior helper bodies remain literal. Four new private lemmas
only isolate linear normalization 和 the supplied two-value E cover.
The public composition proof contains no omega call. No carry search,
native process, original-provider read, or ref mutation occurred.
