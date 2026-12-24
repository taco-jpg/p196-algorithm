# Original T4 returns and full T5 intake: source-level investigation

Status: UNVERIFIED DERIVATION / SOURCE PROPOSAL. No new Lean theorem has been
compiled, replayed or audited. No new module is claimed in this note.
Root owns coordination with researcher19; gauge_review is checking existing
accepted endpoint exclusions independently.

## Exact accepted inputs read

- X07FourStep.Complete, SHA256
  32a9d19b2883ff54708dbe44e39763020e045861bfd5c20b364557080a71dfb6:
  originalWidth, returnedQuotient, original_four_additions,
  original_endpoint_guard.
- X07FiveReturnFullGauge.Main, SHA256
  3a02858dd18577771ab4be70163062a323f98aa2ab8d6063a17ad4045bcd9516:
  FamilySource and familySource_even_mod11.
- X07FiveReturnFullGauge.GuardedFactorization, source SHA256
  2ab88fd9cb00a795672190ed28b265d75cf142e7f7a8bc7c255b9344c1187c20:
  guarded_factorization_unique. Its actual scoped gate receipt reports PASS
  at run 51673616726, source 2fad85f15e19e9419c9d82c6f208089fa67948e1.
  This investigation does not repeat that gate or its independent intake.
- X07FiveReturnFullGauge.FastAbsorption, source SHA256
  35d61d971d01d362419e519911edad40f33e7871ea56d3543dee0128f0ba0552:
  full_even_source_ancestry_bound_five. Exact source read from accepted
  commit 46679bd7dc43e0446bc28832cdd8ca9e7c8bcf1b, Git blob
  db8d13948a8ce2ee7cef0720e18d06b48e470509.
- X07QuotientMod11.Basic: quotientStep_mod11 and ten_pow_mod11.
- X07QuotientAbsorption.Basic: quotientStep_eq_guard and the accepted
  positive scalar-map identification.
- PaperX07PalindromicSources.Signed: signedDifferences is the least-significant
  digit word minus its reversal, with integer subtraction.

## Returned values and full signed words

Put w = X07FourStep.originalWidth family m, K = w+1, and
R = X07FourStep.returnedQuotient family w. Both original widths are odd,
so K is even. Accepted Complete gives the ordinary return at time 4 as
(10^K-1)*R, and gives 10^w <= R < 10^K with R%9=2.

The following exact digit identities are proposed algebraic derivations,
not yet Lean results. The lists are least-significant digit first.

### A / family=false

w=9+10*m, K=10+10*m, R=71*10^(K-2)-6.
Its width-K complement is
10^K-R = 29*10^(K-2)+6, with digit word

    A = [6] ++ List.replicate (K-3) 0 ++ [9,2].

Its full signed word is

    [4,-9] ++ List.replicate (K-4) 0 ++ [9,-4].

Because K-2 is even, R%11 = (71-6)%11 = 10.

### B / family=true

w=13+22*m, K=14+22*m, R=221*10^(K-3)-12.
Its width-K complement is
10^K-R = 779*10^(K-3)+12, with digit word

    A = [2,1] ++ List.replicate (K-5) 0 ++ [9,7,7].

Its full signed word is

    [-5,-6,-9] ++ List.replicate (K-6) 0 ++ [9,6,5].

Because K-3 is odd, R%11 = (221*(-1)-12)%11 = 9.

The displayed lower bounds K>=10 and K>=14 make every repeat count and
decimal-place separation valid. Full word reconstruction could be formalized
using the existing bounded digit uniqueness APIs, but it is unnecessary for
the shorter modulo-eleven exclusion below.

## Immediate full-T5 exclusion at every target exponent

Proposed statement, retaining the SAME physical returned integer:

    ∀ (family : Bool) (m k q : Nat),
      X07FiveReturnFullGauge.FamilySource k q →
      (10^(X07FourStep.originalWidth family m+1)-1) *
        X07FourStep.returnedQuotient family
          (X07FourStep.originalWidth family m) ≠ (10^k-1)*q

Both factorizations are guarded. Accepted guarded_factorization_unique fixes
k=K and q=R. Accepted familySource_even_mod11 then requires R%11=5.
The proposed returned-residue calculation gives 10 or 9, a contradiction.

This does not require a new transition, finite search, digit reconstruction,
or proof of repunit-factor uniqueness. An ordinary full-gauge time-4 wrapper
would additionally consume the pending FourGaugeTransport certificate, rather
than repeat the original T4 dynamics.

## Stronger all-time scalar obstruction

Exact proposed Lean-level statement:

    ∀ (u t k : Nat),
      0 < u →
      u % 9 = 2 →
      (u % 11 = 9 ∨ u % 11 = 10) →
      k % 2 = 0 →
      ¬ X07FiveReturnFullGauge.FamilySource k
        (X07GuardBridge.quotientOrbit u t)

Any hypothetical source occurrence has t<5 by the accepted
full_even_source_ancestry_bound_five. The accepted quotientStep_mod11
equation, transported to the GuardBridge map, says that the next residue
is zero or twice the previous residue modulo eleven. Zero stays zero.

For the only possible source times t=0,1,2,3,4, the nonzero residue sequences
are respectively:

- initial residue 9: 9, 7, 3, 6, 1;
- initial residue 10: 10, 9, 7, 3, 6.

Neither contains 5. Accepted familySource_even_mod11 therefore excludes the
hypothetical source. These are symbolic modular transitions, not computed
quotient trajectories. The already accepted six-step absorption argument
and the before-five improvement are consumed without reproof.

A compact private proof interface, if no equivalent accepted helper is
located, is the scalar modular dichotomy

    X07GuardBridge.quotientOrbit u t % 11 = 0 ∨
      X07GuardBridge.quotientOrbit u t % 11 = (2^t * (u%11)) % 11,

proved by induction from the accepted one-step equation. This supplies only
the missing modular transport; it does not duplicate scalar absorption.

Applying the proposed generic exclusion to either returned quotient R uses
only its accepted positivity/charge-two guard and the proposed residue
calculation. It excludes all later EVEN-width full T5 sources on that same
untruncated scalar orbit.

## Scope boundaries and deduplication record

- No odd-width full T5 source exclusion is established by this argument.
- No scalar iterate after an ordinary guard exit is identified with the
  original ordinary trajectory.
- No nonpalindromicity beyond an accepted guarded bridge is inferred.
- Complete/Terminal contain return values, guards, and accepted finite dynamics;
  the inspected declarations contain no exact full-T5 target exclusion.
- Checkpoint18 Compatibility and IncomingFour concern T3/T5 shared exits,
  not outgoing original T4 return residues.
- The inspected X07QuotientMod11, X07QuotientAbsorption and FastAbsorption
  APIs contain no generic residue-9/10 all-time full-even-T5 exclusion.
- Wider accepted endpoint deduplication and researcher19 ownership coordination
  remain with gauge_review and root. This note makes no claim of repository-wide
  absence before those checks finish.

Native proof executions: 0. Quotient trajectory searches: 0.
Old dependency builds or replays: 0. External mutations: 0.
