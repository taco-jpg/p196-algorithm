# Alternative unbounded ten-ancestor U18 family

Status: all six public endpoints passed strict Lean4.19.0 compilation, original official unchanged-object kernel replay, and a separate full imported type/proof/axiom audit. Decimal P196 remains unresolved.

## Exact new family

In the repository's original folded-word notation, let

G_n = ([1,3,0,12,8,7,12,18,12,18] ++ copies [12,18] n, some12).

The new namespace `P196.Direct196Nongrowth.U18TenAncestor599` proves:

- `family_shape`: the exact complete source word above, including its center.
- `all_rows`: every canonical numeric realization follows the same specified original numeric orbit through all seventeen rows indexed0..16.
- `ten_step_family_reaches_u18`: the SAME numeric orbit at time10 represents the already accepted U_(2*n)=([11,7,18,12,4]++6^(2*n+7),none).
- `ten_step_family_first_palindrome`: no palindrome occurs at any time below17, and time17 is a palindrome.
- `ten_step_family_widths`: source width21+4*n and U-row width24+4*n.
- `unbounded_ten_ancestor_controls`: for every width bound B there is a positive canonical realization with source width>B, the stated U-row at10, and first palindrome17. The realization is obtained from the original exact physical Step semantics, not assumed.

The main result quantifies over every canonical numeric realization, and the last endpoint separately proves such positive realizations exist. Thus the conditional statements are not vacuous.

## Relationship to prior work

The previously accepted F_n first-palindrome15 family has no original physical predecessor, by the new checkpoint b31b3a2e60aea671279c69a4813dd58c51461157. That obstruction does not cover alternative incoming histories of its later U_n word.

This new G_n supplies precisely such alternative histories, uniformly in n. It does not extend F_n backward. Six new finite block-path witnesses join the already accepted old `a4.word (2*n)` at new time6. All ten subsequent physical edges come directly from the accepted `stage_step`; none is independently rebuilt as a new edge result. The original `Segment.pump`, `Segment.finish`, `walk_segment` and numeric representation theorems are reused.

The small digit-obstruction adapters implement the same accepted foundation palindrome criterion used by the earlier family. No separate mathematical novelty is claimed for those helpers, general pumping, realizability, or the older continuation.

This is a terminating control with ten genuine incoming ancestors and unbounded width. It does not prove membership in the196 orbit, arbitrary incoming depth, compatibility with every original global first-hit premise, or impossibility of all finite DFA certificates. No modulo99 alignment is asserted for this new family. A precise preliminary residue calculation is saved separately as an unverified research obligation.

## Verification

Only this genuinely new consumer module was compiled/replayed/audited. All39 accepted imports were reused unchanged. The first compile passed in12.700162002s; unchanged-object replay passed in1.557977690s; the imported audit passed in1.590644259s. All stages returned0, with the identical object SHA2560efb09d4d62dca5df5b99c3fe8f3d6f95102cea8e04dedac50b1c882e77a1174.

All six public axiom inventories contain only propext, Classical.choice and Quot.sound. Six original finite block witnesses are checked by ordinary kernel decide. There are no admitted proofs, custom axioms or native-decide dependencies. Actual commands, output, resources and exact source/object identities are preserved in RESULT.json and logs.

The candidate extractor first tried a fixed cut8, which did not certify steps4 and5. Its actual failed cut records are retained. A saved exact comparison found cut10 works for all needed steps. The formal source uses cut10 and checks every finite transition/loop/terminal component itself; it does not trust the Python diagnostic. Only the first six new edges are needed after identifying the already accepted join at stage4.

## Recovery

The complete source and full audit are included as research .lean.in files; the exact emitted object is transported losslessly in objects/U18TenAncestor.olean.gz. INVERSE_PROVIDER_BINDINGS.json binds the accepted39-provider closure from the predecessor packet. The research generators, finite candidate data, cut failures and precise unproved residue goal are preserved.

Reuse the accepted source/object pairs and the original runtime/compiler/checker pins. Do not recreate provider proof history to repair custody. Main/catalog integration remains separately owned. This checkpoint makes no repository-wide or P196 acceptance claim.
