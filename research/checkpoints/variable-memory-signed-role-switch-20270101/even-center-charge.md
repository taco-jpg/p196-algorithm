# Run26 even-complementary-center charge constraints for the retained reflected stock

2027-01-02. Provider Run26 paper commit 790996f057f9d389e525c2c12c45b9b5e4537cb9, with Run24/25 U=(12,10,10,1), reflected W=(3,4,3,2), overlap O=(15,14,13,3), unique high/overlap inlet H=(9,1,0). This independent local derivation does not rerun the author's arbitrary exterior graph.

## 1. Exact analytic lower bound for a physical G symbol

In the prior recentered G inverse relation, a state s=(p,a,b) means prior raw p, low outgoing a, high outgoing b. The next state q=(r,c,d) is admitted for observed symbol v only if the two emitted digits are in [0,9]:

  L=r+a−10c, H=p+d−10b, v=L+H,

with all carry labels bits, p,r in 0..18, and true low compatibility (a=0 ⇒ p≤9; a=1 ⇒ p≥9), similarly for q. Charge t=p−10a+b satisfies −1≤t≤10 and the exact transition identity t+t'=v+11(b−a).

For any actual 1≤t≤9, H=t+10a+d−11b. The cases a=0,b=1 and a=1,b=0 violate H∈[0,9], so a=b. Then H≥t−1. Consequently any legal observed symbol v≥t−1, independently of the other end's chosen carry.

The charge7 class modulo11 within the actual compatible range has exact t=7. Thus **no symbol v≤5 is possible from any charge7 inlet**. The retained reflected W starts3, so a complementary-center tail reaching that charge can never pass even the first W symbol. This also prohibits a reflected pump's first odd defect complement (total4) at charge7; a redesigned pump would need a first symbol at least6. No enumeration or center approximation is needed.

## 2. Complete analytic constraint for repeated W

Each W=(3,4,3,2) preserves charge modulo11, since its alternating difference is zero.

At any inlet to W, the first symbol3 and the lower bound above exclude t=5..9. Charge−1 uniquely forces H=(9,1,0), whose high emitted digit is9, hence first3 is impossible. The remaining possibilities are t=0,1,2,3,4,10.

* t=4 gives successive charges10,5 modulo11 after the first two symbols. The second state therefore has exact charge5, so cannot emit the third symbol3 (minimum4).
* t=3 gives charges0,4 after the first two. At charge4 the third symbol3 equals the lower bound t−1. Equality forces a=b=1,d=0 and low emitted L=0. Thus r=9,c=1 and the next state is H=(9,1,0), impossible for the final symbol2.
* t=10 may survive one W, but its endpoint must have residue10; this means exact t=10 or−1. Exact t=10 uniquely forces (p,a,b)=(9,0,1), whose low emitted digit in the edge INTO it is at least9, inconsistent with the last observed symbol2. Hence its endpoint is H, and the next W's first3 is impossible.

Thus every path through **at least two complete W repeats** has actual inlet charge in {0,1,2}. Since each W preserves charge modulo11, its terminal residue is also in {0,1,2}. These local charge possibilities are attainable for arbitrary repetition: for t=0,1,2, the genuine zero-carry path (p,0,0) follows
   t → 3−t → 1+t → 2−t → t.
All raw p values are ordinary 0..3, and each adjacent sum is exactly the observed symbol. It is a complete repeated local port loop, not a constructed source or a compatible high/overlap/exterior triple.

## 3. Even complementary center and the exterior-charge obstruction

Let a_h=b_h=7 with h even. The complete terminal tail from the old high inlet H has even length, consisting of paired even/odd symbols, and its reflected counterpart is read in reverse. Let S_A,S_B be the even-positive alternating sums of its a and b words. If the tail contains o ordinary odd spikes (total13) and d defects (total4), then S_A+S_B=(14−13)o+(14−4)d=o+10d. The exact charge recurrence across the high tail, the center7, and the reflected tail gives terminal reflected charge
   k ≡ 7−(−1)+S_A+S_B ≡ 8+o−d (mod11).

For the Run26 exterior boundary class already filtered to old low port K and found to have S_B(exterior)=9 mod11, the simultaneous old high/overlap H equation is z−h≡k+2S_B+8. Requiring z=h demands k=7, matching the proposed even-center remedy. Such a tail must satisfy o−d≡−1 mod11, but regardless of its length or exact coefficients, its charge7 cannot pass the retained W even once by Section 1. Therefore merely changing to even complementary center while demanding charge7 at the old reflected stock does not repair these boundaries.

**Important limitation:** Run26's 32 boundary states were filtered by the old low port K (charge2). They do not characterize all exteriors for a changed low charge. The inability to pass charge7 is unconditional locally, but the claim that k7 is required applies only to those retained boundary charges, or another independently justified requirement k7. Redesigned exterior/low-port combinations remain open.

If the high/overlap H and retained W are kept, at least two W repeats permit only k=0,1,2. The same exterior charge equation and even-center tail condition now impose:

  k=0: exterior S_B≡7, tail o−d≡3 (mod11).
  k=1: exterior S_B≡1, tail o−d≡4 (mod11).
  k=2: exterior S_B≡6, tail o−d≡5 (mod11).

These are exact necessary redesign constraints, not simultaneous feasibility certificates. In particular they do not replace the actual binary positive retention, digit-split intervals, all three traversals, or real center. No new genuine growing predecessor, actual temporal renewal or Lychrel seed has been established.

## Verification

EvenCenterCharge.lean exact detached blob 4b1aabb64881663288635101776f9b30a7878513. Local strict Lean4.19.0 stdin compile exit0; all fourteen printed endpoints use only standard axioms (or subsets). It contains the analytic middle charge gate, arbitrary W path charge invariance, the complete two-repeat inlet constraint and explicit local cycles, and the conditional even-center/exterior charge arithmetic. The original physical word/retention geometry is the prior Run24–26 paper adapter, not imported as a full original-semantic Lean theorem. Independent official kernel check pending. No larger cap graph, scalar A scan, or new temporal horizon was run. The local port check was used only as an independent confirmation of the analytically derived W transfer possibilities.
