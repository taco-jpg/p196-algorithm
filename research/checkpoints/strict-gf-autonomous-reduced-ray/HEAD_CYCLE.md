# Necessary two-column exterior cycle of the autonomous strict-GF reduced ray

2027-01-02. Independent analytical and local Lean result using the exact original-ray criterion in [README.md](README.md). Not a full-ray closure or Lychrel witness. The finite head arithmetic explicitly preserves both orientations of 0/9 mismatches. The combined two-site body belongs to a separate researcher; this excludes its particular initial exterior, not the body with a redesigned exterior.

## Exact physical reduction at the two ends

Use the autonomous provider [StrictGFReducedRay.lean](StrictGFReducedRay.lean), exact blob be82078422859bfb97cbe464385f28833ea59fc1. At padded ray width m, the ray value R must satisfy the genuine gate 11R+2<9·10^m. Its next deficit J=10^m+11R+2 has width exactly m+1, and the new ray is red(J), as defined by the provider. After the first reduction, every mirrored pair of ray digits is equal or opposite 0/9 by the original kernel-checked `red_pair`. A ray satisfying the gate has highest digit <=8. The arguments below use m>=2 so that both end pairs exist (after one macro this holds even for a one-digit initial ray).

Write the head state as (x,l,y,z) = (MS first,LSD first,MS second,LSD second), with pairs (x,l),(y,z) equal or opposite 0/9. Let d be the actual incoming affine carry at column m−1 (the high second digit). In forming J the two low output digits are

    a0=(l+2)%10, a1=(l+z+floor((l+2)/10))%10,

and the high second and first are

    b1=(x+y+d)%10, b0=x+1+floor((x+y+d)/10).

This comes from the original `affRaw` at columns 0,1,m−1,m. All intermediate affine carries are binary. The actual gate excludes b0>=10, so b0 is the true high digit; no arbitrary padded overflow is allowed. Let q0=a0+b0 and q1=a1+b1. For the reduction of J, let h be the actual incoming carry at its high second digit during the symmetric addition J+rev(J). The low outgoing carries through the first two columns are c0=floor(q0/10), c1=floor((q1+c0)/10); the high outgoing carries are b1c=floor((q1+h)/10), b0c=floor((q0+b1c)/10). By the exact mirrored carry orientation in original `red`, the next four head digits are therefore

    (q0−9c0, q0−9b0c, q1−9c1, q1−9b1c).

These are genuine nonnegative digit expressions on a physical input. At actual widths m+1 their reflection axis is precisely the one used above. We allow the two bits d,h independently (so this is a necessary overapproximation, not a claim that every choice has a physical middle). Rejecting a successor with high digit>8 is necessary for its next gate, and preserves all physical 0/9 choices through the paired-digit condition. The finite relation counts only the first two mirrored pairs, not a fixed cap length, bounded-width orbit, arbitrary interior, or a simulation hypothesis.

## Necessary eventual exterior

For insight, if the leading pair is matched x=1..7, the high next digit is obtained from q0=2x+3+c with c=floor((x+y+d)/10). Thus leading transitions are 1→5/6, 2→7/8, 3→9/1, 4→2/3, 5→4/5, 6→6/7, 7→8/9. Leading8 must have c=0 by the gate, then q0=9 and the next high digit9 fails the gate. Hence 2 and7 cannot stay in an infinite gated path. Leading0 allows lower endpoint0 or9, accounting for the two opposite/matched cases; its successors enter the preceding lead graph. Leading6 cannot repeat indefinitely: its high second y+d<=3 makes the next second high 3+2y+d for matched y, with only y0,d0 permitting another low-enough second, then y3 jumps to9; opposite high0/low9 gives2 or3 and the same obstruction. Leading5 repeats only with high affine carry1; for matched y>=5 its next high second is 2(y−5)+d except the q1=9 carry gives0. This strictly decreases y; the y4,d1 tie and the opposite 9/0 choice likewise give0 or1. Thus an infinite path must eventually use the cycle of leading roles 1,5...,4,3.

The second columns settle the exact recurrent cycle. At the 5→4 exit the new second high must be9 to allow 4→3 and then 3→1. The only way to reach that high9 is matched old second4 with d=0 (a raw18, so the new second is matched9). Opposite high0/low9 at the 5→4 exit gives q1=9 or10, hence reduced high0 or1, not9. The following 4→3 then has second6 or7; second6 forces next leading1 second0 (possibly opposite9) and cannot return to the viable 5 exit. Thus it must be7, and the 3→1 must emit matched second1. Then 1→5 gives second4 or5, of which5 falls to0/1 on another 5, and second4 with a repeated5 tie gives0. The only recurrent solution is

    (1,1,1,1) → (5,5,4,4) → (4,4,9,9) → (3,3,7,7) → (1,1,1,1),

with high affine inner bits d=0,0,1,1. The complete local certificate below handles all transient cases (including alternative second 0/9 orientations) and proves the eventual claim without assuming the initial head in this cycle.

There are exactly 120 admissible local states: 10 first-pair choices (matched0..8 or high0/low9), and 12 second-pair choices (matched0..9 or either opposite). The algebra above gives 205 distinct necessary edges. Removing states with no surviving successor has counts 27,25,22,9,8,4,2; the remaining 23 states have a unique four-state recurrent cycle, with a rank of at most7 on the transient live states. The Lean source encodes explicit dead and live ranks and checks the inequalities for each of the 120 states and four choices of the two bits. Dead rank strictly descends on every possible edge; live transient distance strictly descends on every live edge, and the distance-zero cycle has unique live successors. Therefore every infinite necessary exterior trace reaches the stated cycle within seven macros. For an arbitrary initial full ray, the provider ensures the paired condition after the first step, so this necessity holds from then on (within eight macros from the root).

In particular the matched head 56 (state code66) is dead (rank4, its only possible next matched heads are52/53). Hence that initial exterior, irrespective of width, interior site placement, or choice of true center, cannot survive all gates. This does not exclude a two-site body starting with a different genuinely reachable exterior.

## Third-column and clean-center compatibility (not closure)

In the recurrent four phases above, the low affine incoming carry into the third digit is c=0,0,1,1, the high affine outgoing carry from the third is d=0,0,1,1, and the low symmetric-add incoming carry into the third is a=0,1,0,0. For matched third digit w and high deeper affine bit e, writing y for the matched second, its symmetric raw is

    q=(y+w+c)%10+(y+w+e)%10, d=floor((y+w+e)/10),

and its new high reduced digit is q−9*floor((q+a)/10). Direct attachment of the pure scalar 2/8/5 body at the third column cannot follow the recurrence: in phase (1,1), matched third2 gives6/7 not8, third5 gives3/4 not2, and third8 (required e=0) gives9 not5. One local matched waveform w=(0,3,6,2) with e=(1,1,0,1) transports correctly through the four phases, but its first phase requires the fourth high digit9 and another affine carry1. It is not a direct scalar seam or a full finite collar. No further collar enumeration is undertaken.

There is an independent clean true-center adjustment for the selected staggered-body initial ray: if its LSD half p terminates (4,0)^K, take the odd actual padded ray p++[4]++reverse(p) rather than p++reverse(p). The immediate central affine adjacent sums are all4 with zero carries (at least two strict guards on each side), giving uniform reduced8 at the new real center; an undisturbed scalar block then cycles 8→5→2→8. This is compatible with the true parity of the autonomous width increase, but the repaired center does not replenish the body or fix the dead head56. A single exact padded integer check with K=6 gives width87→88, ten centered8, head56→53, and the first two gates hold. No additional trajectory or infinite center claim follows.

## Verification and scope

- [ReducedRayHeadCycle.lean](ReducedRayHeadCycle.lean), exact source blob `0d43f0827d601055ac8ddf1d94b9c0369219ca7e`: strict Lean 4.19.0 (-t 0, warnings as errors) and official lean4checker replay exit0, 11 marked endpoints, standard axioms only. Exact Git hash was checked before source compilation. This is a local Std-only necessary head relation/rank proof, with `eventual_cycle` conditional on its Trace. It does not import the original ray provider; the exact adaptation of actual autonomous rays to that Trace is the analytic carry argument above.
- [head-cycle-audit.js](head-cycle-audit.js), exact JS local rank reconstruction (not a cap scan) and one selected physical padded-ray center check. The local certificate is universal only for these two-column necessary equations.

The original independently kernel-verified autonomous existence theorem is unchanged. No full actual finite ray satisfying every gate, no recurring two-site births, and no decimal Lychrel existence proof are supplied.
