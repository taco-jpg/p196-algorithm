# Twelve-affine zero-arm bit selection

## Status and scope

The paired source is 42b75e8933d6263b8e2776c690ed198e73ef0bdb. Both new endpoints are complete Lean candidates, with literal full imported audits. Native compilation and an independent paired-source review remain pending. The source imports only accepted Foundation and Actual196OuterOneGlobal. Nineteen private declarations are copied byte-for-byte from the disclosed source donors; no donor module is imported, and no old accepted proof was rerun.

This is a conditional statement about one canonical row of orbit 196. It neither proves that the displayed row occurs nor supplies a global branch selector.

## The corrected zero arm

For the target prefix [12,1,9,0], the incoming step cannot grow: a growing output's outer coefficient is at most 10. The nongrowing cell equations give outer predecessor coefficients 6 and 0. The third coefficient has two correlated possibilities, not one.

| Actual carry r at depth 3 | First predecessor P | Low cuts of P | Reflected cuts of P | Next predecessor Q | Last predecessor first three |
| --- | --- | --- | --- | --- | --- |
| 0 | [6,0,9,10] | [0,0,0,0,1] | [0,0,1,1,0] | [3,0,4,15] | [1,10,1] |
| 1 | [6,0,14,9] | [0,0,0,1,1] | [0,0,1,1,1] | [3,0,7,4] | [1,10,3] |

The omitted second row falsifies the earlier proposed single-arm local profile. The source preserves an ordinary kernel `decide` statement verifying the two scalar cells responsible for that omission. The rejection record keeps the exact candidate and corrected profiles; it does not label a local scalar assignment as an original196 occurrence.

Both P and Q must themselves have nongrowing predecessors. A growing image with outer coefficient 6 has second coefficient at least 5, and one with outer coefficient 3 has second coefficient at least 2. Their displayed second coefficients are zero. These exclusions use the actual growing emission formula and its shared carries.

Writing r for the actual low carry of P, the compact profiles are P=[6,0,9+5r,10-r] and Q=[3,0,4+3r,15-11r]. The next row begins [1,10,1+2r]. The x=9 mixed-carry wrap corner is retained in the scalar reasoning: it emits 9, so it cannot give the required third output 4 or 7. No blanket exclusion of that corner is used.

## Same-history contradiction

The first endpoint has explicit guards 3≤k and 5≤W. Each incoming call chooses a canonical representative of the actual preceding orbit value. Canonical value uniqueness transports the full nextColumns relation to the caller's exact digit witness. Nongrowth proves that the predecessor width is the same W, before the subsequent call is made.

After three calls, the last row is canonical for orbit 196 at k-3, has width W, and starts [1,10,1+2r]. The accepted Global theorem applies to that same row. Its positive-second-coefficient clause gives 10≤(1+2r)+2. Since r≤1, this is impossible. Global is never applied to an unrelated word, nor is [1,10] alone declared forbidden.

## Affine selection and actual predecessor

The second endpoint starts with the same canonical target prefix [12,1+9a,9+9c,9e], three bit bounds, and the existing correlations a≤c and e≤c. Outer 12 again forces nongrowth.

The first two cell equations give predecessor coefficients 6 and 5a, low carry at depth 2 equal to 0, and reflected carry there equal to 1-a. If a=1, the existing a≤c and c≤1 force c=1. If a=0, the actual third cell excludes c=1: output 18 is impossible with low inlet 0 and reflected inlet 1. Thus c=a.

If a=0, both c and e are zero. The first endpoint then excludes the exact same target row, retaining both local a=0 histories above. Therefore a=c=1. The remaining actual cell equations give the canonical predecessor [6,5,9,4e], low cuts [0,0,0,0,0], and reflected cuts [0,0,0,0,e]. The endpoint includes its full admissibility, nongrowth, exact nextWidth, and all in-range nextColumns identities.

## Intended later caller

The current paired source does not import the pending TenTwelve frontier. A separate caller can use its exact b=0 row at time k-8 and width W-3. The original guard k≥11 supplies the selector's three preceding times; the existing frontier width bound supplies W-3≥5. This would append the selected predecessor at time k-9 on the same width. The other frontier branch must remain unchanged.

## Verification limits

The author executed 48 static/API/reuse checks and 1,064 bounded assignments for only seven new scalar implications. The latter are diagnostics, not native Lean acceptance or a whole-history census. Both source and full audit were read back completely and their bytes, Git identities, and SHA256 digests match. R134 separately checked the corrected algebra symbolically; the genuine source review is assigned to Incoming and remains pending in this packet. No original endpoint, native process, archive validator, binary read, or ref mutation was used.
