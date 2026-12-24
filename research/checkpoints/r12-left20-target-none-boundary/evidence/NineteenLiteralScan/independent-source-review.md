# Original run19 scan and certificate review

Status: source-level mapping and stored-record consistency review passed.
This is not Lean acceptance. No native process or trajectory rerun was
performed by the reviewer. The original `edge`, `normalize`, and `follow`
functions were not executed during this review.

## Bound artifacts

- Exploratory script SHA-256:
  `ffa6e998afc4ffa49525e167ab36bf1c1e6413b1b285846bd2ac591ffcec8d98`.
- Exploratory result SHA-256:
  `dc404d919e96d2dc9019e6d815699bec0ddecbb4342808af70b6facf865b1de5`.
- Domain source SHA-256:
  `2e663c3107565985b4c5e0f545705ca56a93a908282e2c91d01b070888ab75fd`.
- Certificate source SHA-256:
  `12824a27e02b89bd22e965f54530c138549c217e3c4fe29bbc313ff863ad307a`.
- Actual consumer source SHA-256:
  `d177be8ba5e14b2854f47da7a7bc13f0d9d39e9746a4a38b9b986e3df5b67fa0`.
- Exclusion source SHA-256:
  `7ffee9ad6049624ee925d6cad80b20e027a4c2ec1572c2bed1e9a51f8487e926`.
- Additionally reviewed table adapter SHA-256:
  `192947e588fb21dbc13dc498a20a91f69469eb35b18aaba8ea616effcce78acc`.

All nine input hashes recorded by the exploratory artifact match the
current reviewed files. The table adapter is fieldwise `ofPublic`; its
table lookup at a phase below76 uses the corresponding published frame.

## Python-to-original mapping

No transition mismatch was found. Python normalization uses the original
digits/exit recurrence on natural coefficients. `max(1-c,0)` is exactly
the natural subtraction in the LEFT high inlet and low pad.

The left constructor overwrites both low heads with `[9*(1-c)]`, both
high-right pads with `replicate f.highRight0.length (9*c)`, both suffix
guards with true, and the target-right pad with nines of the original
target-right length. The script implements these same overrides. Its
high-left pad and prefix guard are selected by the actual full reverse
exit, using the original frame's two branches.

Python `zip` truncation matches `List.zipWith`. The next row is exactly
the original `drop targetLeft.length` followed by `take 20`. The complete
window is compared to the original target-left word, this extracted row,
the two neutral suffix coefficients, and the modified target-right pad.
No extra target-width or target-boundedness filter is inserted.

The loop advances the exterior label by `(t+n)%76` while retaining the
current complete word. It does not reset or identify words after76 steps.

## Stored-record audit

The existing artifact contains exactly1444 distinct pairs, equal to the
full product `0 <= x < 19`, `0 <= t < 76`. Each initial word is exactly
`x :: replicate 19 9`. The read-only audit checked4202 stored trace entries:
phase progression, initial words, next-row crops, Boolean field shapes,
recorded window equality, source bounds, accepted prefixes, and final
rejection markers are internally consistent.

Every record rejects, with at most14 accepted edges. Thus the latest
reported failure is the fifteenth attempted edge (zero-based index14).
Failure flags count932 high-guard failures and742 full-window failures;
these categories overlap. These are observations about the stored Python
artifact, not a proved finite certificate.

## Lean semantic bridge

`Domain.originalFollows` references the original accepted private
`NonSaturation.follows` constant directly. `survivors` retains the exact
228-edge horizon and all19 times76 starts. `Certificate.survivors_eq_nil`
uses `decide +kernel` on that original predicate. It does not import the
Python output as an assumption or use a replacement checker.

The accepted `actual_follows` theorem forces an actual complete LEFT20
cap to satisfy that original predicate at every actual row. The physical
consumer obtains `x <= 18` from full source boundedness and uses the same
row at index modulo228. It does not assume an odd carry clock or equate
rows76 apart. The existing upper bound19 is reused to turn rejection of
the literal nineteen-tail shape into the upper bound18.

The reviewed Exclusion wrapper discharges the three explicit emptiness
premises by `survivors_eq_nil`: no literal nineteen-tail row, tail bound18,
and nonabsence of the SAME supplied realized predecessor. Its three
applications introduce no new assumptions or replacement states. Their
acceptance still depends on successful verification of the certificate
and its complete dependency chain.

## Metadata correction

The exploratory artifact's `paired_lean_target` string combines the
module path with the declaration name. The exact declaration is
`NeutralNineBoundaryClock.NineteenLiteral.survivors_eq_nil`, in module
`P196.NeutralNineBoundaryClock.NineteenLiteral.Certificate`.
This is a naming correction only; the original artifact was left unchanged.
