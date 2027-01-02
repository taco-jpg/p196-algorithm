# Exact two-clock postcontact return obstruction (2027-01-02 UTC)

Status: unrestricted mathematical reduction with exact finite carry-set certificate, executed JS audit and independent original integer differential controls. Not Lean kernel verified; no existence witness. Original reverse10, step, orbit, IsLychrel and DecimalLychrelExistence unchanged.

Read current main affine-run-existence-20261231/README.md (blob 66ad84aefb47ecf4e51fba825def85b58aa57e96), centered-nine-master-debt-contact-20270102/README.md (19a0802d3939cc01fe3033342fd18502a76b8cef), contact-immediate-rebirth-20270102/README.md (153876c23f527c78067b7ed296d8acee6ec6cf73), original lean/P196/Foundations/LychrelDigitSums.lean and lean/lean-toolchain v4.19.0. Recent main commits reviewed include 337d28b19934b531b82bff3ee9adc49e675602bc and 990a3c7a9408ece2ceb9c01affa4f90f39d58c8f. No repository-wide novelty claim.

## Main result

Write X_r = literal 904 9^(2r) 508. For every r>=1 even, no first contact of a maximal symmetric centered-nine reserve can be followed by X_r exactly two original clocks later. In particular the selected family r=18+12k cannot renew at this delay, even via arbitrary physical caps or same-next aliases. For a flat overshoot the exact rank restriction is r odd; growing exhaustion and flat exact exhaustion are impossible for every r>=1 at this delay. This excludes an entire arbitrary-rank return architecture, not a finite scan or a DFA lower bound.

Let N be the last precontact numeral, W=step(N) its contact, Y=step(W), X=step(Y). From the preceding checkpoint, X=X_r forces the last edge F (first digit 9), Y even with exact folded raw row [8,10,4,9^r]. That inverse uses physical outer carry (0,0), forces the first three q values and then 9 with carry (0,0) to the true center. Conversely that folded row produces X_r. No restriction on individual mirrored splits is needed.

Flat exact exhaustion has W=H 98 T even, innermost raw q=17. To reach even Y requires F. Its innermost raw pair is 15 or 16 (low emitted digit 7 or 8, high emitted digit 8), not 9. Impossible.

The other two contact cases have N odd with true central digit 9 and maximal stock exactly one. For flat overshoot W odd with true center 8, so W->Y must G; for growing exhaustion W even, so W->Y must F. Thus the respective complete calendars are FGF and GFF. The following exact carry closures address both with arbitrary exterior raw pairs.

## Combined outer-to-inner carry transitions

Let (l,h,a,b,z) denote the incoming low and outgoing high carries of the first clock, the analogous carries of the second clock, and the pending previous high digit z from the growing clock. All carries are binary; z is a decimal digit. Choose old raw q in 0..18, positive for the first outer pair, and next high incoming carries H,B in {0,1}. Require floor((q+H)/10)=h; write d=(q+l) mod10, e=(q+H) mod10.

For FG (flat overshoot, then growth), initialize (0,0,0,1,1). The first clock folded raw value is w=d+e. Require floor((w+B)/10)=b. The next target folded raw digit is t=z+(w+a) mod10. The next state is

    (floor((q+l)/10), H, floor((w+a)/10), B, (w+B) mod10).

At the true old center, l=0 and h=1 express exact center-8 overshoot. b=1 expresses the carry out of doubled center 8 in the second clock. The final target raw pair is z+6+a; require it to equal 9. These are exact carry equations at the true center, not a padded center.

For GF (growing exhaustion, then flat), initialize (0,1,0,0,1). The first growing clock folded raw value is w=z+d; require floor((w+B)/10)=b. The next target folded raw digit is t=(w+a) mod10+(w+B) mod10. The next state is

    (floor((q+l)/10), H, floor((w+a)/10), B, e).

At the true old center require h=1 (doubled 9 always carries), form w=z+8+l, set B=floor((w+a)/10) to join the true even midpoint of the second clock, and require floor((w+B)/10)=b and (w+a) mod10+(w+B) mod10=9.

In either case after processing the prefix 8,10,4, process k=r-1 further target nines by the exact same transition; test the final nine by the center condition. The old number has exactly r+2 pairs and center 9. These state equations are necessary for every physical preimage regardless of pair splits. Conversely a valid path realizes an integer with the prescribed q, e.g. choose left digit min(9,q), right digit q-min(9,q); the positive outer q ensures true width. All accepted FG witnesses also satisfy the original maximal-stock and contact conditions as verified below. GF has no accepts even without imposing extra maximality restrictions.

## Exact arbitrary-rank closure

The executable audit enumerates only the local q,H,B possibilities, not the rank domain. Let S_k be the set after prefix and k further nines. Exact state sets repeat: FG S_1=S_3, GF S_5=S_7. Since each subsequent nine applies the same deterministic set update, equality proves all later repetition by induction.

| k | FG state count | FG accepting | GF state count | GF accepting |
|---:|---:|---:|---:|---:|
|0|8|1|4|0|
|1|16|0|4|0|
|2|16|2|4|0|
|3|16|0|8|0|
|4| periodic | periodic |8|0|
|5| periodic | periodic |12|0|
|6| periodic | periodic |12|0|
|7| periodic | periodic |12|0|

FG accepts only even k, hence odd r; GF never accepts. The exact repeat checks compare full state sets, not cardinalities. Together with the direct flat-exhaustion argument this proves the main result for all even ranks. This is a finite exact certificate for a prescribed return pattern, not a lower bound for arbitrary invariant automata. It does not exclude immediate returns, or returns delayed three or more clocks, or a different family with odd r.

## Verification

audit.js (commit ea757da6848d2d407021fab68a998a0dca089b27) executed in a JS runtime; exact set repetition and acceptance pattern passed; reconstructed 79 accepted state/rank FG paths for r=1..80 and checked physical original integer steps, true widths, maximal initial stock one, zero contact stock, target folded row and exact X_r. Zero GF paths. The finite witness controls are supplementary, not the proof of the rank exclusion.

Independent Python differential check exhaustively realized each positive-outer raw word with center 9 and inner raw pair !=18, at r=1,2,3. Restricted to zero stock after first clock and the FG/GF calendars:
- r=1: 860 FG controls (1 hit), 2771 GF controls (0 hits).
- r=2: 16246 FG controls (0 hits), 52619 GF controls (0 hits).
- r=3: 308608 FG controls (4 hits), 999753 GF controls (0 hits).
Total 1,380,857 physical controls; all 5 hits produced literal X_r at the third clock. Counts are diagnostic only, not the unrestricted proof.

Next decisive obligation: allow contact-to-return delays >=3, or adopt an odd-rank birth chamber (then prove reachability and self-renewal rather than merely existence of local preimages). For the existing even-rank family the entire two-clock postcontact renewal branch is now excluded; the one-clock branch remains subject to the earlier alternating packet and calendar constraints. No all-time safety or closure certificate.

Local lean/lake not found; no Lean 4.19 kernel claim, no change to original definitions, no axioms or proof placeholders introduced. Serotine not used to avoid displacing other agents. DecimalLychrelExistence remains unproved.
