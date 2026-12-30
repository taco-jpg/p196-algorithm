# Three-column / five-row actual carry supplier

Status: SOURCE_MATH_API_REVIEWED_NOT_INVOKED; independent root source/math/API peer closed.

## Concrete result

The new module P196.W20ScalarT240.ThreeColumnFiveRowCarrySupport links three appended actual coefficients to the existing five-row carry boundary at phases21–25. It introduces three public theorem endpoints, two definitions 和 one proposition-valued record. Existing finite tables, checker predicates, tree transports 和 all cohort source selections remain exact.

For an actual row Q at time t 和 retained depth n, define

    P(t,Q,n) = (Q[n] + (Q[n+1] + (Q[n+2] + H_t(n+3))/10)/10)/10.

The existing 6f23 actual-prefix theorem supplies H_t(n)=P(t,Q,n), the intermediate high carries, bounds on all three coefficients 和 the inward bit, 和 the complete take(n+3) expansion. The new RowFacts record retains those complete statements. Its projected-bound field follows from the same coefficient/inward bounds by symbolic Nat arithmetic.

## Same five rows

The five tag values come from the actual rows at b+21, b+22, b+23, b+24 和 b+25. The retained depths are respectively12,12,12,12,11. Four actual short edges use those projected tags. Four actual extended edges retain depths15,15,15,15,14 和 each source row's own inward carry at depth15. No carry is selected independently of its row.

The original query's forced-carry code is

    c22 + 2*c23 + 4*c24.

The new proposition equates this code to the same expression in actual H22(12), H23(12), H24(12). This code's bit order differs from e20e's tree tagIndex=4*first+2*middle+following. No equality between those two encoding conventions is assumed.

The low21 field of the local prefixBoundary is also identified with actual lowCarry(b+21,Q21,12). The existing prefixBoundary_offset theorem handles b in {0,80,160}. The existing caps_closedCellB_eq_false theorem then excludes any supplied sound closedCellB predicate on this boundary. The original-premise wrapper selects the already-defined extendedCellB 和 its existing extended_cell_closed proof.

## Original mathematical contract

The public original-premise theorem preserves the exact fifteen-binder block of 2f6f24, including hw12 和 h36. Its conclusion begins with the explicit condition 15≤width. Width15 is not derived from the original premises.

The wrapper reuses ForwardPrefix656f16 和 IncomingTwelfthd432 to supply the actual V,a,d,K,x,y relation, the phase21 take10/take12 strings, 和 the exact phase21 partialRaw output. Its c value is rewritten to the same three-column projected inlet used by the five-row bundle. There is no saved-preimage, future-tree, arbitrary carry, or later-guard premise.

The h36 hypothesis is retained to preserve the public original15 interface; the local phase21–25 carry relation itself does not require a future guard. Terminal22FiveRowJointCutGuards a47e was inspected. Its targetGuard alias is unnecessary for this local link, so the new source imports the smaller sound cell predicate supplier directly.

## Remaining proof obligations

This source provides the actual-row projection link. It does not assert membership in a JSON preimage/witness list, complete a finite future cut, derive width15, prove that any cap exists, or exclude any of the four computational root labels. A consumer using a saved finite list must still establish that the actual record belongs to that list 和 then apply the corresponding finite certificate.

PersistentThirdColumnSupport6f23 remains source-only. Four imported modules belong to Native195 with original outcomes unobserved in this packet: ClockZeroFiveRowBoundaryCompatibility, FiveRowCarryTaggedPrefixTransport, ClockZeroFiveRowDeltaCellFinite 和 Terminal21IncomingTwelfth. The historical Native103 UNKNOWN qualification on IncomingTwelfth is retained. No pending dependency is relabeled as accepted.

## Validation scope

The author comparison verifies complete source/type/body pins, the exact original binder string, eight actual edge schedules, the five actual carry projections, 21 complete called project APIs 和 the 156-module import closure. All650 static comparisons pass. This is author validation, not an independent peer or a Lean run.

There was no Lean, controller, fixture, native, recurrence, model, query, census, original-object acquisition, object installation, or activation action. The new source remains outside the frozen195 和 sealed304 scopes.

## Independent review

The root reviewer independently checked the unchanged complete source, all six declarations, 21 complete called APIs and the original15 contract. All538 checks passed in review5d88c2cee13563ca63b01ac6b6daf7cb30b01603, with complete comparison5dae23d4019ed1848b75e03b26431dac4bc0f8cc. This verification-only update preserves every source/API/import/native-status byte and all original packet descriptors. The source remains a conditional width15 fallback supplier; the simpler sparse four-root proof does not require it.
