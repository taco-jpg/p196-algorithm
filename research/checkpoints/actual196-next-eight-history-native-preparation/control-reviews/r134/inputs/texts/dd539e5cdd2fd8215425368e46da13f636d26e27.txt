# SAME v1 incoming continuation — source only

The supplied target is an actual canonical row at (k,W), with W>=9 and folded prefix [9,16,12,6+9h], h<=1. The source constructs the SAME actual predecessor at (k-1,L), preserves its canonicality, admissibility, exact next width, and every column join. It makes no assertion that such a target occurs.

## Nongrowing branch

The successive NgCell equations force source [4,18,5,13+4h], low carries [0,0,1,0,1], reflected carries [0,1,0,1,h], and L=W. In particular both h0 and h1 remain. No unproved mode exclusion is inserted.

## Growing branch before the actual-history selection

The low head quotient and reflected head equation give source head18 and low1=1. Exact second and third inversions give source [18,7+9b,5+9c], low2=b,low3=c, reflected1=b,reflected2=c. The fourth equation gives h<=z, source fourth1+9z-h, low4=z-h, reflected3=z. If h=1, it forces c=0,z=1,reflected4=t=1. These are symbolic equations with bounded carries; no enumeration is executed.

## First mixed-bit exclusion

For b0/c1, the actual source is [18,7,14]. Head18 cannot be emitted by a growing predecessor (the existing exact outer bound is10). Its SAME nongrowing predecessor has [9,3,17]. A growing incoming row cannot emit second3 after head9, so the next SAME row is [4,11,18]. That prefix has neither incoming mode: nongrowth gives first two source columns2/5 with low2=0,reflected2=1, which cannot emit third18; growth gives source second7 or16, delayed third at most8, hence emitted third at most17. Every step uses the actual canonical predecessor and preserves width before the next actual call.

## Second mixed-bit exclusion

For b1/c0, the actual source is [18,16,5] with fourth<=10. Its SAME nongrowing predecessor has [9,8,2] with fourth<=15. Exact subsequent nongrowing inverses give [4,14,0] with fourth<=17, then [2,7,0] with fourth<=8, then [1,3,10] with fourth<=3. The possible decimal wraps are retained when obtaining these upper bounds. Each growing alternative is excluded by its actual delayed emission, not a head-only bound.

The accepted public PrefixObstruction.no_overflow_outer_ge_two forces any incoming image of head1 to grow. Exact [1,3,10] inversion gives source second2+9a and third8+9b. Its delayed fourth is at least7, contradicting the retained upper bound3. Thus the second mixed case is impossible.

Consequently b=c, giving the stated diagonal growing prefix [18,7+9b,5+9b,1+9z-h]. This is a consequence of actual earlier rows, not a conclusion about arbitrary locally feasible profiles.

## Width boundary and whole-history attachment

When h=1, low4=z-h=0 and reflected4=t=1. At L=8 those are the same carry, so L=8 implies h=0. No other small-width case is silently assumed; the target W>=9 already gives L>=8.

The complete consumer imports the current width parent and applies the new endpoint to its exact retained r@(k-3,W-2) when v=1. The new actual predecessor is at k-4. Deleting the1664-byte inserted conditional recovers all2712 raw parent-type bytes, including the prior v0 width12/clock18 conclusion and every existing p,q,r,v,h,t field. The new public types are1704 and4376 bytes with11 and9 explicit callers, respectively.

## Evidence boundary

The actual pair is f100ac6622ff2ee881373b786c066f445e8b94f7. Author128 static checks inspect complete source/API/custody and exact reuse. They do not elaborate Lean. No scalar census, accepted proof replay, original endpoint, opaque object read, native workflow, or ref action occurred. Genuine review and future native acceptance remain pending; the fixed native eight is unchanged.
