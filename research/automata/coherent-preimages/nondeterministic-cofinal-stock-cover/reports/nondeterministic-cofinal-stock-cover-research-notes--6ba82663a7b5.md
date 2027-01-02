# Nondeterministic cofinal coverage and backward pumped internal-stock synthesis (2027-01-01)

Status: paper argument, exact computational checks, incomplete constructive search; NOT Lean-checked and NOT a decimal existence proof. Intake main 2ce21389eae4e1df17a24854b6acdbca9d43ca1f, requested terminal-scalar-front at 2988f90fd609a1841e5451016ae96a8bb506e15d, README, docs/CURRENT_STATE.md, original LychrelDigitSums.lean and lean-toolchain reviewed. No accepted all-time decimal certificate found. No original definition changed.

## Exact cofinal coverage

A physical folded word q has entries 0..18, q0>0 and an optional actual middle digit. Its literal successor is independent of the split into the two reflected digits. State (x,z,p,b) tracks low incoming carry, high outgoing carry, previous high emitted digit, and actual unequal-pair flag. For a coefficient q and high incoming y require floor((q+y)/10)=z. Low output l=(q+x)%10, high output h=(q+y)%10, new low carry floor((q+x)/10). F emits l+h; G emits l+p and updates p=h. Initialize x=0,z=g,p=g,b=false. Even source center requires x=z; odd center uses 2d+x with the actual center digit d, including the extra physical pair or middle on G. Accept only genuine nonpalindromic outputs. Nondeterministic composition and exact bisimulation preserve the full language.

For phased languages L_i and exact safe images H_i, if their union is infinite, there is growth in each complete phase cycle, and each L_(i+1) minus H_i(L_i) is finite, backward descent through safe physical predecessors eventually reaches a finite set of exception roots. Arbitrarily large target widths give arbitrary safe depth. Determinism of the folded successor and finite pigeonhole give a finite positive root whose first successor avoids palindromes at every time, including time zero in the original definition.

For inclusion at folded lengths >=K, retain a single nondeterministic left state i, right subset S and saturated length k=min(K,length). At each (i,k) retain inclusion-minimal S only: transitions preserve subset containment, so any rejecting suffix for a larger subset rejects the smaller one. A fully exhausted antichain worklist proves cofinal inclusion. A resource cap gives UNKNOWN, not inclusion.

An infinite exception is certified separately: a left accepting path with prefix a, nonempty returning loop b, suffix c, and right subset S after a such that delta(S,b) is contained in S and delta(delta(S,b),c) rejects the actual center. Monotonicity proves that a b^k c is a genuine exception for every k>=1. No bounded sample or approximate SCC premise.

## Executed results

Exact strict-FG head phases: (8,12,9), (17,5,0), (8,13,5), (17,6,11), (8,14,8), (17,8,17), (8,16,16), (17,13,14). Initially arbitrary interiors, then exact safe images restricted to the next head. Four complete rounds built without full determinization, exceeding the preceding round-3 determinization stop. Even/odd phase NFA sizes: 44/7; 160/158; 2750/596; 10020/6774.

4980 ordinary integer singleton image comparisons and 500 random full-product versus antichain inclusion comparisons passed. Fifteen exact infinite-hole lassos verified: one in round1, one in round2, all eight phases in round3, five phases in round4. Example round4 phase4: prefix (8,14,8,2,0,0,0,0), loop (0,0), suffix (1,11,5), actual middle6. It belongs to the preceding refinement and not the next for every exponent >=1. At K20, four round4 even-phase inclusion checks reached 30000 nodes, hence UNKNOWN. The seven-round command timed out after round4; no round5 verdict.

## Constructive backward pumping, autonomous calendar

A family T(k)=P W^k S has nonempty exterior P, nonempty internal tile W, nonempty center collar S and actual center. Invert the exact physical transducer on its prefix, one repeated period W with a literal return of (x,z,p,b), and suffix/center. Repeat this same loop k times. This produces a source template with potentially changed tile W' of the same length, changed collars, actual center and clock. Absorb extra target periods in collars and normalize source repetitions to obtain an exact exponent offset. Each accepted edge maps the genuine source family into the target family for all sufficiently large exponents and excludes an output palindrome.

A returning template cycle with G>0 actual overflows has total exponent gain G/(2*|W|), a positive integer by exact physical width and parity return. Choose a large enough finite initial exponent satisfying all intermediate thresholds, then induct over cycles; growth guarantees nondepletion. Starting at the first safe successor handles time-zero nonpalindromicity. This is an actual sufficient existence certificate, not a fixed terminal stock search.

Executed backward scout: 640 initial nonconstant-tile families, 752 discovered/expanded templates, 112 retained exact symbolic family edges with at least 224 ordinary decimal cross-checks, zero recurrent SCCs. Both clocks allowed. Incomplete search: one target-period loop, up to one absorbed period per end, total collar length <=24, at most60 partial paths per layer. No general exclusion or actual witness.

## Reproduction

Decode each source: base64 -d cover.py.gz.b64 | gzip -d > cover.py (same for pumped_predecessor.py). Python 3 standard library. Run python cover.py test; python cover.py 7 (resource timeout possible); python pumped_predecessor.py. Executed SHA256:
- cover.py b30e856ed5c84cd587364eae3d3742b999be2bc08978cbd4ba69394eabcd1de3
- pumped_predecessor.py 6e467f1890cbb271ac85d315e9c9d478ab86673dfe79b347c5a28fda827221d6

Lean executable absent. No Lean invocation or verification, no admitted proof or custom axiom. Next: synthesize a selected cofinal sublanguage via backward pumped family graphs with multi-period loops and multiple independent stocks rather than extend full image depth. All-time existence remains unresolved.
