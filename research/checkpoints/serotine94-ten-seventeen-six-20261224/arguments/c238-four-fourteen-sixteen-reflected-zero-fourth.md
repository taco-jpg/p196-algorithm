# Same-word reflected-zero refinement for [4,14,16]

Status: author source argument; independent review and native Lean execution pending.

## Caller and reused results

Supply the same p -> u -> v -> w physical edges, four widths, Admissible LP p, Prefix w LW 4 14 16, and carry w (LW-3)=0. Admissibility propagates along those exact edges. The existing FourNineAndFourteenSixteenIncoming theorem supplies the entire nongrowing v -> w cover, including v=[2,7,8], v.low3=v.high3=0, and LW=LV. The existing OneThreeFourteenAndTwoSevenEightOlderGrowth full10 theorem is applied to the same p -> u -> v; it excludes the [1,3,14] incoming alternative and retains the complete growing cover on u.

The new result preserves both whole predicates. In particular u=[11,5+9*A,3+9*B], u.low3=B, LV=LU+1, and the exact reflected carry bits remain attached.

## Fourth column

The target high equation is 0=(w3+w.high4)/10, hence w3<=9. On v the exact equation 0=(v3+v.high4)/10 makes both residues in the nongrowing fourth emission unreduced: w3=2*v3+v.high4. Consequently v3<=4.

Put X=u3, B=u.high2, C=u.high3, H=u.high4, Y=v3. The complete current growth record and local high equation give

C=(X+H)/10, Y=(X+B)%10+(3+9*B+C)%10, X<=18, B,C,H<=1, Y<=4.

These imply exactly the following necessary alternatives, with an unspecified H left free:

| B | C | X | H | Y |
|---|---|---|---|---|
| 0 | 0 | 0 or1 | free bit | X+3 |
| 0 | 1 | 10 | free bit | 4 |
| 1 | 0 | 0 or1 | free bit | X+3 |
| 1 | C | 9 | C | 2+C |
| 1 | 1 | 10 | free bit | 4 |

One short proof separates X<=8, X=9, and X>=10. The Lean proof instead splits the same bounded B/C cases, with an explicit X=9 branch. These are scalar implications, not an occurrence search or census.

## Width consequence

The cover already gives LU>=5. At LU=5, symmetry equates u3 with u1=5 or14; at LU=6 it equates u3 with u2=3 or12. The new fourth alternatives are 0,1,9,10, so both widths are impossible. Thus LU>=7 and LV=LW=LU+1>=8.

## Exact scope

No canonical word, clock, additional physical map, global exclusion, or occurrence hypothesis is introduced. The earlier C=1 return still needs its genuine canonical older maps before it can instantiate this statement. The local letters B and C in the scalar lemma refer to carries of u, not automatically the earlier chain's c-bit.

The source imports the two existing public cover modules and does not copy their classifier proofs. Its context is the literal six-module source basis plus the new module, seven nodes and nine project import edges, with Std as the only external import. Original3 custody is reused without accepted proof replay or new original acquisition.

BP's independent bounded algebra response corroborated only the scalar X<=8 / X=9 / X>=10 partition; it is not a whole-source review. An unselected author typing draft had one incorrect admissibility-propagation argument tuple; the selected source corrected that exact call before publication, with a complete inverse.
