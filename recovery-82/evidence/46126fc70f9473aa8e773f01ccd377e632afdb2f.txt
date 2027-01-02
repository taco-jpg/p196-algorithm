# Exact all-rank entry obstruction for the alternating-low birth chamber (2027-01-02 UTC)

Status: unrestricted mathematical argument with a finite exact reachable-set certificate executed in Python; no Lean kernel verification, no existence proof. Original reverse10, step, orbit, IsLychrel, DecimalLychrelExistence definitions untouched. Read current main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), alternating-low-stock-free-birth-20270101/README.md (099f1021171b3b27cf9def981a3919d8c776320e), nonuniform-alternating-packet-contact-20270101/README.md (30d17fcd813c5b848c12db9bc0f1f7fb727170ee), original foundations (8a865176625283648a8a20dd2411ed77670eb0a2). Recent commits included 3ffc3e1febe7282691f42834de76688efd6eafd3, 1af36d35b5646186899bdc5204739d92e6c10e4e, 27f13efbe1dd3c816246f93884394d3c1f6ea064 and 2e7cb40a5e0646cf25b15fdbfe42b77b5f9ff33e. No repository-wide novelty assertion.

## Theorem: entire prior birth chamber is an early-orbit phenomenon at large rank

Use the previous complete 120-cap family of odd folded rows

    T(a,b,p,r) = [a,b,v;c],
    11<=a<=18, 10<=b<=17, a+b>=28, 0<=p<=17-b,
    r>=1, r congruent to p modulo 2,
    v=(p,9-p,p,9-p,...) of length r,
    c=(9-v_last)/2.

The prior GF/GG birth theorem is valid, but for every r>=9, no positive decimal orbit can have folded row T at index >=5. In particular no arbitrarily late regenerative entry into this chamber at increasing rank exists. Moreover its literal first growth output cannot be attained at index >=6 for r>=9, even via a same-next alias of either admissible source width.

This excludes the specific proposed sparse-factor-to-alternating-low birth return, not the sparse-factor approach in general. It does not exclude other stock-free chambers, or a route to the second output using a different intermediate state.

## 1. Unrestricted inverse carry argument

A physical width-preserving clock F has outer low carry 0 and outer high outgoing carry 0. Its first input raw pair s is positive, and its first output folded sum is 2s+h where h in {0,1} is the high incoming carry, with s+h<=9. Thus s=floor(q/2) for output head q. Five consecutive F clocks cannot end with head a<=18: their starting head would be floor(a/32)=0. Consequently any orbit reaching T at index >=5 has a suffix G F^d with 0<=d<=4, where G is one actual width-growing clock. Because T is odd-width, the G source must be even-width and every subsequent F source odd-width.

The exact inverse F cut has outside state (l,o) and inward state (u,h): l is the incoming low carry, o the outgoing high carry, u the outgoing low carry, h the incoming high carry. For candidate source raw pair s in 0..18, write

    s+l=10u+D, s+h=10o+E, 0<=D,E<=9.

The target raw pair is D+E. At the true odd center, source digit z and target digit c satisfy 2z+l=c+10o. At the first pair require s>0, which is exactly the existence of a canonical positive source split. Initial outside state (0,0) enforces actual F width.

For inverse G with even-width source, add e, the preceding outward high output digit, to the cut state. Initial (l,o,e)=(0,1,1) accounts for the genuine appended leading 1. The target raw pair is D+e, and the next cut is (u,h,E). After the last source pair, require u=h and E equal to the actual target center. These are precisely the center and carry matching conditions; no phantom center or padding is introduced.

Compose d inverse F stages (latest first) with one inverse G stage. Process target q from outermost to innermost. At each position enumerate s=0..18 and h=0,1 independently at each stage, pass its source raw symbol to the next stage, and retain the tuple of inward cut states. Enforce positive source head at every stage. At the last cut, invert the d center digits successively using the exact integer equation above and enforce the final G center condition. Necessity follows from the actual carries. Sufficiency follows by choosing any canonical digit split for the earliest folded source and then taking the original integer step at each clock: raw mirrored sums determine all output digits uniquely, and the cut and center tests ensure exactly the target folded row. This sufficiency does not assert all-time safety; the five reported concrete witnesses additionally check finite safety.

## 2. Exact infinite-rank finite certificate

For each of the 120 cap triples and each d=0..4, start with the outer carry tuple, process a,b, and then iterate the alternating symbols p,9-p. Store the complete reachable cut-state set together with parity of the number of processed interior symbols. Once that pair repeats, both transitions and all future center acceptance decisions repeat. At a positive interior length r test acceptance only when the last symbol is odd, using c=(9-v_last)/2. Thus this is an exact finite closure of the infinite parameter domain, not a bounded scan over r or a DFA lower bound. No time horizon cutoff is used. Empty state sets are handled by the same repetition rule.

Executed audit.py (commit 5136015202d7cc14b63ee3690be60cd292febea3) yields all five accepted (a,b,p,d,r) combinations below. All accepted indices lie strictly before the recurring set cycle starts; hence there are no unreported larger r values.

|a|b|p|d|r|cycle start|first repeat|positive literal source|
|--:|--:|--:|--:|--:|--:|--:|--:|--:|
|17|13|2|2|2|8|10|99195044|
|17|13|2|4|2|7|9|91060001|
|18|11|0|2|4|18|20|996997045084|
|18|11|0|3|4|22|24|949278000302|
|18|15|0|2|8|22|24|99969865497000030594|

600 exact reachable-set closure computations; largest reachable set size 12, maximum first-repeat index 24. No hits for d=0,1. Five literal exception witnesses passed the original integer reverse-and-add operation with exactly the specified G F^d widths and nonpalindromicity throughout. There are only three distinct exceptional target cap/r combinations, all r<=8. This proves the claimed large-r exclusion subject to the explicit finite certificate, independently of any safety constraint.

## 3. No same-next escape at the first birth output

First, at fixed source width L the output determines the symmetric raw word uniquely. If two raw words R,S have identical integer output, let e_i be the difference of their ordinary addition carries, with e_0=e_L=0 (same final carry). Then R_i-S_i=10e_(i+1)-e_i. Symmetry implies 10(e_(i+1)-e_(L-i))=e_i-e_(L-1-i). Since e_i in {-1,0,1}, both sides must vanish. Thus e_1=e_L=0, and e_(i+1)=e_(i-1) for i>=1. All carry differences and all raw differences vanish.

The prior first birth clock G sends T to a fixed literal numeral of width L+1. Its outer digits from high to low are 1 and a-10; its next inward high and low digits are a-9 and b-9. Any other positive source of the same output has width L or L+1. Width L is excluded as a different folded source by the uniqueness just proved. For a width L+1 alternative the clock would be F, in which the leading output digit must be at least the units digit (same raw outer s and incoming high carry 0 or 1, no overflow). If a>=12 this contradicts the actual leading 1 and units a-10>=2. The only remaining a=11 forces b=17,p=0. The next mirrored digits are then 2 and 8. In any F output at a mirrored pair the digits are (s+l) mod 10 and (s+h) mod 10 with l,h binary carries, so their difference is in {0,+1,-1,+9,-9}, not 6. This excludes the width L+1 alternative as well. Therefore any occurrence of the literal first output must have had a preceding T of exactly the same rank.

2090 independent physical split controls verified the first growth output and its exterior digits with original integer reversal/add, including the a=11 boundary. This is a regression check of the paper proof, not its basis.

## 4. Consequence and next decisive obligation

The constructive large-stock birth family is useful only as a finite initial launch, not as a renewing chamber reachable at arbitrarily late clocks. This is a stronger obstruction than the earlier need to exhaust literal centered stock: it excludes even first-output coalescence for the entire 120-cap family. Pivot to a stock-free interior allowing mixed high/low packets, or directly target the second GF/GG output by a genuinely different physical predecessor. For the latter, solve exact same-next/center compatibility without assuming the first intermediate belongs to this prohibited chamber, and find a return from sparse-factor dynamics that increases rank. Any proposed return must still preserve actual nonpalindromicity on every clock.

No local Lean/lake executable was found; no Lean proof, custom axiom, or kernel result claimed. Serotine not used to avoid displacing other agents. No all-time certificate obtained. DecimalLychrelExistence remains open.
