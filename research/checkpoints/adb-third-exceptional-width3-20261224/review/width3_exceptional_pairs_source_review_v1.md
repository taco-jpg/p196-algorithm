# Width-three exceptional pairs: independent source review

**PASS for semantic source review. Build, official replay 和 axiom audit remain unexecuted.**

The review binds `TransparentThirdExceptionalPairs.lean`, 22,330 bytes, SHA256 `71ff36ce068c84d190e6922d5ec2954b67817e4cb36e1ed535f8a3f10fcbc381`. Its direct imports are accepted `TransparentThirdCycle` 和 `Lean.PrivateName`; it has no pending SCC dependency. All eight public endpoint statements were inspected.

## Symbolic inverse

Put `q=(x+r)/10`. The original domain gives `q≤1`. The two rank-two intervals imply `b=a%10+a/10`, `1≤b≤7`, 和 `y=(x+a/10)%10+a%10+q≤17`. With `h=(y+s)/10≤1`, the exact original formulas become `d=2*b+1+h` 和 `z=y%10+(y+s)%10`. The original guard remains explicit; it also follows from `b+h≤8` on this domain.

For target `(4,9)`, the first equation forces `b=1,h=1`, hence `a=10`. Then `y≤10`; the target third coefficient forces `y=9,s=1`. The quotient cases give exactly `x=8` or `x=17`, with `r` unrestricted within its binary bound. Both converse branches hold.

For target `(10,8)`, the first equation forces `b=4,h=1`, hence `a=4` or `a=13`. The third coefficient forces `y=14,s=0`. The `a=13` branch has `y≤13` 和 is impossible. For `a=4`, `x%10+q=10` forces `q=1,x=9,r=1`. The converse holds.

The retained-source theorem correctly uses original `keep1 ⇒ hasIn` to exclude `x=17` at `a=10`. The result is exactly the opposite exceptional retained predecessor, with its actual intermediate pair 和 carry restrictions. No numerical enumeration was performed.

## Physical 和 cycle scope

The transport theorem uses the accepted original `third_pair`, the actual suffix carries initialized by `1-exitClock`, 和 `Q ((2*(i+1))%(4*m))` as its target. It keeps the last closing edge. Empty suffixes retain their actual boundary carry values. All cycle endpoints retain positive `m`, original `Cycle m Q`, width ≥ 3, initial head0 和 bounded coefficients throughout the original return.

The proof first establishes exceptional-target ⇒ opposite exceptional source. A separate finite backward-propagation lemma then makes exceptional membership constant around the complete `2*m` even-vertex return. Only after this step does the proof establish strict parity alternation, allowing either initial orientation. This is a projected pair itinerary; it does not assert a full-row period or existence.

The private-name references resolve to the original accepted rank-to-alphabet 和 reverse-carry bounds. No weakened local guard, omitted carry, fourth-coordinate assumption, shorter assumed period, or replacement transition was found.

## Exact-width-three exclusion

The original `TransparentStep` third conjunct is `(norm 10 W 1).2=c`, accessed correctly by `hstep.2.2.1`. For `W=[0,a,x]`, this forward exit is `(x+a/10)/10`. It equals0 for both exceptional pairs. Original phase zero requires `entryClock0=1` 和 `exitClock0=1`, so neither exceptional pair can occur at `Q0`. The full-cycle dichotomy then excludes them from every even vertex at exact width3.

The ordinary branch remains possible at the level of these statements; this theorem does not exclude all width-three cycles.

## Verification boundary

No concrete semantic defect was found. The accepted-source dependency, arithmetic domain, unchanged guard, physical clock binding 和 closure direction were checked by source reading 和 symbolic reasoning. No Lean, checker, controller, numerical enumeration, or graph query was executed. Actual compilation, official object replay 和 the exact eight-endpoint axiom audit remain required. Metadata mappings will be reviewed separately when frozen. Existing sources 和 the three-target recovery bundle remain unchanged.
