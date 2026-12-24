# Original0110 modular control: pending native verification

Exact ordinary trace, independently evaluated with integer reversal:
464090 -> 554554 -> 1010009 -> 10010110 -> 11111111.

Widths: 6,6,7,8,8. Actual terminal-carry clock: 0,1,1,0.
All five numbers are zero modulo11; modulo9 values are5,1,2,4,8.
All earlier four states are nonpalindromic, and the fifth is palindromic.

Original paired source: [4,15,4,4,15,4].
First successor: [9,10,9,9,10,9], with the maximal interior9-run [2,4).
The exact source interval [2,4) is [4,4]; physical cuts at2,4 have carries1,0.
Its reflected cuts are4,2, with carries0,1. Thus the new physical interval
adapter must retain the reversed boundary orientation and midpoint overlap.

The accompanying complete Lean source is a single literal conjunction proved
with kernel reduction, but it has not yet been compiled or replayed.
There is no actual196 membership or arbitrary earlier-history claim.

Purpose: rule out discarding all original0110 events merely from mod11=0 and
mod3!=0; also provide a concrete central-overlap control for the new grammar.
This does not replace the unbounded actual-orbit exclusion obligation.

Reuse check: GitHub code search for464090 found two substring matches, neither
this integer/control: PrefixBatch4K6/K6C000Data015 contains64640903 etc.; X17
pair78_checkpoints.csv contains15405896484640908056. Existing accepted control
29091007 has a distinct01110 clock and does not establish this four-step0110
case. No existing exact464090 theorem was found in the inspected results.

