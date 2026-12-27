# Complete actual incoming alternatives for the five-seven family

**SOURCE_ONLY_UNCOMPILED.** The author checker is separate from Lean compilation 和 independent review. P196 remains unresolved.

## Actual selected predecessor

For an actual canonical F of width W>=5, let s=1-h-b. The retained guards are h,b,c,j<=1, b<=c, h+b<=1, s+c<=1, j<=s, 和
F=[5,7,2+h+5*b,4+5*c+5*s+5*j].

`actual196_five_seven_shared_family_incoming` selects one SAME canonical predecessor p at clockk-1, width L>=4. It retains Admissible, nextWidth=W 和 the complete all-column map to the original F. The branch disjunction concerns that single p.

### Nongrowing branch

L=W. A bit q, the actual low carry4 of p, satisfies s<=q<=s+c:
- prefix [2,13,10+h+3*b,1+3*c+8*s+2*j+5*q];
- low [0,0,1,1,q];
- high [0,1,1,s,1-c-s+j].

The first paired cell gives2, the second gives13. The third fixes10+h+3*b with next low1/reflecteds. The fourth exact equation retains q; it must not be replaced by a unique carry in the c=1 cases.

| F prefix | Nongrowing predecessor prefix | q |
|---|---|---|
| [5,7,2,9] | [2,13,10,14] | 1 |
| [5,7,2,14] | [2,13,10,16] | 1 |
| [5,7,7,9] | [2,13,13,4+5*q] | 0 or1 |
| [5,7,3,4] | [2,13,11,1] | 0 |
| [5,7,3,9] | [2,13,11,4+5*q] | 0 or1 |

### Growing branch

L+1=W 和 j=0. Four selected reflected carry bits a,v,w,t remain:
- prefix [14,2+9*a,h+5*b+9*v,4+5*c+5*s-(h+5*b)+9*w];
- low [0,1,a,v,w];
- high [1,a,v,w,t];
- h0/b0 implies v<=a, v<=w 和 t<=w.

Head5 forces source14. Second7 forces2+9*a. The third cell gives h+5*b+9*v; the zero-third boundary carries the v<=a/v<=w conditions. The fourth cell forces j=0 和 retains the final reflected condition. Thus [5,7,2,14] excludes growing input, while the other growing cases remain.

The existing concrete physical witness7112441017 ->14213883134 has prefixes [14,2,1,3] ->[5,7,3,4] with a=v=w=t=0. Its complete earlier record is reused as a positive control; no new numeric search or orbit196 occurrence claim is introduced.

## Exact full-parent composition

`actual196_two_fourteen_fourteen_five_seven_clock_frontier` applies this inverse to the already selected mZ/mH inside the existing high-second guards. It introduces nZ/NZ 和 nH/NH at parentclockk-13, retaining the strict adjacent clock, complete column join, actual canonical row 和 both branch width equations.

The full19650-byte parent is recovered by inverse of two1735-byte conclusion insertions. The new full type is23120 bytes. Both actual generic1932-byte 和 full23120-byte types are repeated literally in the imported audit, with21/9 explicit callers. Every old guard, selector, witness, growing alternative 和 p/q/r remainder remains.

## Verification scope

All six new scalar implications were checked on their bounded integer domains. Satisfying-premise counts are1/3/7 for the nongrowing cells 和4/21/29 for the growing cells, with no counterexample. This is a scalar check, not a graph census or Lean result. The primary Lean source contains complete proofs using the paired-cell equations 和 omega. Native compilation 和 independent source/API review remain pending.

## Precise open return obstruction

The new profiles do not yet return to a closed finite family. A reserved next obligation concerns an admissible incoming [1,6,T,U]: prove T<=15 和 T=15=>U<=9. Its formal proposition is preserved in `research/OneSixHighThirdObligation.lean.txt`; no theorem of that proposition is claimed in this checkpoint. Root's separate [1,6,12,18] work remains distinct. Both current target boundary j values remain retained.
