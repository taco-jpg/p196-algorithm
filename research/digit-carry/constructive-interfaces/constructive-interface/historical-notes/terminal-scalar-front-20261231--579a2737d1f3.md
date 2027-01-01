# Terminal scalar-front drift, 2026-12-31

STATUS: Paper proof plus independently executed arithmetic checks; NOT a decimal existence proof and NOT Lean-checked. No change to the original definitions. The user-selected target is existence of any finite positive seed.

## Exact physical front rule

Let a folded row consist of a nonempty prefix p followed by a maximal terminal stock s^k, k>=1, where s is even, 0<=s<=18. Its true center is absent or the actual digit s/2 (raw center coefficient s). Let a be the last symbol of p (a != s), x its actual incoming low carry, r=floor(s/10), d=(s+r)%10, s'=2*d, y=floor((a+x)/10), u=(s+y)%10, v=(a+r)%10. Since s is even, either entering bit gives outgoing carry r. All stock emitted digits except possibly the first low-side digit are d; the first low-side digit is u. The high carry at a is genuinely r, because the terminal stock and actual center fix it.

For F (no overflow) the first stock position emits folded coefficient u+d, and the preceding pair emits (a+x)%10+v. If u+d=s', then y=r. The preceding pair cannot also equal s': if x!=r its sum is odd; otherwise equality forces a congruent to s mod10 and its outgoing carry y=r excludes the other congruent value. Thus F never retreats the maximal terminal stock front; it extends the nonstock prefix by one iff y!=r.

For G (overflow), the new high-side leading carry shifts the pairing by one. The first old stock position instead has coefficient u+v. Every further position is s', including any new final pair. The actual center toggles presence; if present it is digit d.

Exact equality u+v=s' holds iff (2<=s<=8 and a=s+9) or (10<=s<=16 and a=s-9). Indeed y=r would imply a=s by the same congruence/carry argument. For r=0,y=1 equality requires v=s-1, impossible at s=0 and otherwise forcing a=s+9. For r=1,y=0 equality requires v=s-8, impossible at s=18 and otherwise forcing a=s-9. Both exceptional cases work for either incoming x.

For fixed extremes s=0,18 there is no exceptional G. Each overflow advances the nonstock prefix by exactly one pair, every F by zero or one. If G(t) counts overflows, the whole folded width gains at most ceil(G(t)/2). A surviving terminal stock therefore satisfies k(t)<=k(0)-floor(G(t)/2). Positive reverse-add integers strictly increase and cannot stay bounded in width forever, so G(t) is unbounded: no single finite terminal extreme stock can persist forever. If p is empty initially, only s=18 is canonical, and one overflow gives first coefficient 9, reducing to the nonempty case. This does not exclude internal stocks, stock recharging, moving center collars, or general decimal Lychrel numbers.

Other even scalar cycles are 2,4,8,16,14,10 and 6,12. They must exploit the exceptional G condition, not just bulk stability.

## Executable local arithmetic check
```python
for s in range(0,19,2):
    r=s//10; d=(s+r)%10; ns=2*d
    for a in range(19):
        if a==s: continue
        for x in (0,1):
            y=(a+x)//10; u=(s+y)%10; v=(a+r)%10
            if u+d==ns:
                assert (a+x)%10+v!=ns
            exceptional=(2<=s<=8 and a==s+9) or (10<=s<=16 and a==s-9)
            assert (u+v==ns)==exceptional
```
All 360 local cases passed. Independent direct-integer tests checked 99,990 steps and next-palindrome predicates, 20,000 physical scalar-front transitions (including actual centers), and the 139 clocks plus exact final endpoint of MultiwallRecharge.

## Constructive scouting

Source blobs 46e7fa07eba49cd88a456e5e7a2d902f28186f17 and 75932ab0c391ae32e8d3db6969a8e54d49e7dc61 recovered and independently replayed; raw center some 2 at clock139 denotes actual digit 1. Actual P53 exterior low port cycle is 100101011010, reverse port its complement, GFFF repeated. For an opposite-port nine stock, the exact cap-only transition is given by the full reflected cap with one sentinel nine on each side and low incoming L; require outgoing 1-L. On G append the emitted high sentinel digit before folding (the physical global pairing shift). Trim leading nines and retain true center. All 24 reference phases matched direct physical steps. A periodic cap at the same phase would yield a full growing exterior-stock-center cycle with sufficiently large finite reserve; no such cap was found.

- Random folded run scout, 5000 trials x 500 steps: 2,272,959 nonbad states; no clipped run-signature dominance return.
- P53 cap scout, every normalized width 0..4 and 1,000,000 random caps widths5..24: 2,433,531 trials, 2,615,800 accepted transitions, no cycle or horizon survivor at horizon1000. Largest newly explored memoized depth26; not an unmemoized lifetime bound.
- Exact free exterior with cyclic even terminal scalar 4 or6: 133,388 accepted seeds each, 12,805,493 / 13,229,704 nonbad states, no exact return at horizon120. Best terminal debt +48 / +60. No all-width exclusion for these cycling scalars.

Next: seek a nondepleting physically compatible renewal of internal stocks or a cyclic-scalar front repeatedly realizing exceptional G. Do not repeat fixed extreme terminal-stock searches. No Lean executable was available in this independent execution; source-only drafts must not be registered as checked.
