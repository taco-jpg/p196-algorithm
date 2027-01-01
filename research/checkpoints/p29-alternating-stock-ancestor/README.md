# P29 alternating-stock ancestor and centered extreme birth

**Status:** exact original-decimal five-clock family, independently replayed numerically with all four independent full-carry insertion loops. No infinite forward invariant, no recursive finite-root selector, and no decimal Lychrel existence proof. This is not presented as an original Lean kernel theorem.

The P29 exterior is the known A0 from `centered-stock-relay/P29NeutralOddRelay.lean` (blob 825dd6e6109a599758e75a52b43ffb4427d60883). Its exterior clock and opposite-wire waveform are independently recorded in `paired-radix-phase-debt/check.py`:
```
g   = 00001110001
ell = 00111010011
```
Here ell denotes the low carry bit at a genuine ordinary nine Opp stock. A3 and A8 below are the corresponding trimmed head caps. V is a new two-layer inverse wall, not the old high-stock wall.

For every u,k,v,j>=0 take the actual even folded source
```
A3 · 9^(6+u) · [1,10](8,10)^(3+k)[8,17,9]
   · 9^(6+v) · V · (4,14,14,4)^(3+j)
```
with no center. It has original physical five-clock F,G,G,G,F output
```
A8 · 9^(20+u+2k+v) · W8 · 18^(11+4j), center 18.
```
All literal cap arrays are in the companion executable.

The original intermediate true centers (doubled middle digit, or None for even width) are None, None, 18, None, 18, 18. All six rows contain an odd ordinary raw pair sum in the first 25 cells, so no literal integer with that folded shape is palindromic. The checker constructs an actual positive integer of the full source shape by digit pairs a=min(9,q), b=q-a, uses original BigInt reverse-and-add and compares every folded row and true center. Thus no virtual-clock or omitted-center assumption is used.

## Construction: two independent periodic source stocks

At phase3 F then phase4 G, the local source tile is
```
[1,10](8,10)^r[8,17,9]
  F -> [4,0](18,0)^r[18,14,9]
  G -> [14,4]9^(2r+1)[14,4].
```
The joint F/G start/end ports are (lF,hF,dF; lG,hG,dG)=(1,0,0;1,0,9). After the first two cells the exact cycle is
```
(1,0,0;0,1,1) --(8,18,9)--> (0,1,0;1,0,8)
                 --(10,0,9)--> (1,0,0;0,1,1).
```
Edge labels are (source raw, F image raw, G image raw). A final (8,18,9) step with outgoing G state (1,1,9), then (17,14,14),(9,9,4), closes the original outer cut. This is not a free carry choice: each edge satisfies both exact ordinary equations and the boundary cut.

The two phase5 markers [14,4] erase under G,G,F with genuine ell sequence 0,1,0. The local anti-difference auxiliary calculation is y=50 ->045 ->9504 ->5445, whose last word is palindromic, hence all four raw cells become 9. The surrounding Opp stocks supply one next ordinary cell at each G; sufficient gap separates the two marker supports. The base and the full-port periodic insertion proof below certify this jointly for four independent parameters without relying on a virtual overlap.

At the right wall, V has phase4 raw image
```
[5,8,5,6,8,8,6,6,5,3,0,13,17,9,0,1,2,9,3,8,8,7,9,4,0,9]
```
and phase5 raw image
```
[15,13,13,11,14,16,14,12,11,8,3,4,12,7,10,1,3,11,12,11,16,15,16,13,4,9].
```
This exact F/G product changes (1,0,0;1,0,9) to (0,0,0;0,0,9). Thus the true even closed terminal source loop (4,14,14,4), whose F ports go 00->01->11->10->00, emits four matched-00 nines in F. G then emits four matched-high eighteens and the genuine old-even terminal emits center 18. The terminal stock is freshly born, not merely inherited through the macro.

## All four lengths independently variable

The base parameters are u=k=v=j=0. At every one of the five original transitions, the exact complete physical port (low, reflected high, and pending digit, pending=0 on F) agrees at the following two cuts bounding each insertion block:
```
cut 28, period 1: 9 -> 9 at all six rows
cut 35, period 2: [8,10] -> [18,0] -> [9,9] on remaining rows
cut 44, period 1: 9 -> 9 at all six rows
cut 78, period 4: [4,14,14,4] -> 9^4 -> 18^4 on remaining rows
```
An insertion of a closed physical walk repeats the exact source/output labels, leaves subsequent ports unchanged, and therefore retains the genuine terminal condition. This is true for each of the four disjoint blocks and every clock; induction on insertion counts proves arbitrary independent nonnegative u,k,v,j. The source and final literal widths for the base are 172 and 175, with 3 growth clocks; every insertion increases both widths by twice its block length. The executable checks the original literal arithmetic on 216 complete sample rows, all exact cut loop closures, and the target formula. The induction is on closed physical port loops, not extrapolation from these finite samples.

## Existence gap

The output is an ordinary phase8 P29 two-stock timer row, not a return to the new source grammar. The fact that different old digit words share this future does not mean an actual forward orbit can jump to an earlier word. A valid recurrence needs a genuine subsequent physical path, possibly through terminal contact or a change of exterior clock, to another source of this grammar or another rigorously closed safe family. Similarly an existential inverse-cover argument needs all backward chains to be safe and eventually land in a uniformly bounded finite set of literal roots; this finite bridge alone has no such implication.
