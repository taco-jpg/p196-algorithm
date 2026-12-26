# Actual196 six-row clock: bounded late A0 gap

Status: source-only; independent review and strict Lean compilation are pending.
Module: P196.Actual196AZeroSixClockGapBound.

## Exact proposed conclusion

For t>=110, m>=1, 2*m+9<=L, and the same canonical digit function d for
orbit 196 t, the nonfull A0 prefix
wordPrefix (columnSum d L) (m+5) = ZeroGapA.target m 0
implies m<=6.

This statement does not require a new palindrome or first-hit assumption.
It retains all hypotheses of EarlierClock's actual A0 theorem. It leaves
the six positive gaps, earlier ages, and the separate B alternative open.

## Physical history used

EarlierClock provides the actual fourth predecessor h at time t-4 and
width L-2. Its folded row begins with16, then exactly the known run of
nines through indices1..m+2, and has the required return16 at indexm+3.
The same h has six earlier canonical rows. In chronological order their
widths are L-4, L-3, L-2, L-2, L-2, L-2, followed by h itself at L-2.
The first two steps overflow and the remaining four do not.

The two-overflow clock is actual-orbit information. Its alternative
nongrowth predecessor prefix [5,4,10] was excluded in EarlierClock by the
existing accepted actual196 W3 result at the same time t-10. No new W3
closure or census is generated here.

## Local certificate and physical lifting

The finite frame stores14 natural values: the oldest two rows' previous
coefficients and current low/delayed-high carries, followed by the four
same-width rows' low and reflected carries. For each column, the oldest
coefficient lies in0..18 and the six reverse carry choices lie in0..1.

The source proves that the actual frame transition equals the explicit
local function. The overflowing rows use the real delayed digit at i-1;
their stored high carry has index width-i+1. The four nongrowth rows use
the current mirrored coefficient and high carry at width-i. The seven
finite choices are instantiated by the existing physical rows, so a
new coefficient completion or digit realization is never selected.

The starting frame is
(9,0,1,10,1,1,0,0,0,0,0,0,0,0).
The four high zeros are derived from the actual successive head outputs
1->2->4->8->16. They are not inferred from final carry0 alone.

After0..10 consecutive nines the level sizes are
1,1,2,6,9,8,13,7,4,2,0.
The ten nonterminal levels contain53 distinct states. An earlier saved
prose count63 was an addition error; the actual tables were unchanged.

There are53 closed kernel-decision certificates for target9 and two more
for target16 at level9. They cover66,880 finite assignments. An independent
V8 arithmetic evaluation checks the direct digit formulas against the
separate balance formulas over those assignments. This arithmetic audit
does not replace the pending Lean kernel check.

After nine nines neither a tenth9 nor16 is possible. If m>=8, actual column10
is9. If m=7, actual column10 is the existing return16. Both are impossible,
so m<=6.

## Surviving return16 frontiers

For m=1..7, the complete local successor counts after m+2 nines and a16 are:
m1:4, m2:4, m3:7, m4:4, m5:2, m6:2, m7:0.

Every exact state, incoming state, and finite transition witness is saved
in the separate frontier artifact. They retain the reflected carry data.
Nonempty frontiers are necessary local possibilities only; they do not
certify a full symmetric canonical numeral, a center match, or an actual
decimal196 occurrence. Those are the remaining sources of constraints.

## Dependency and execution boundary

The closure has139 modules:137 exact accepted inputs, the reviewed but
strict-pending EarlierClock, and this new source. It has230 project edges
and5 Std imports. There is one direct project import: EarlierClock.
The source has733 lines,75 declarations,55 finite certificates, and two
printed endpoints. No accepted object was decoded, rebuilt, or replayed.
No helper, Lean process, native process, original rerun, or gate activation
was invoked. Frozen History01 is unchanged.

The intermediate m<=7 source is preserved with its original draft
metadata. The stronger source has a complete reversible text delta.
Decimal196 remains unresolved.
