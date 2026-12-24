# Independent mathematical and API review by Serotine18

Status: SOURCE/API REVIEW PASS. The two new sources remain pending their owner's native verification. This review performs no compiler invocation, official replay, new finite census, source edit, or mathematical acceptance claim.

Frozen inputs:

- NeutralSmallFlanks.lean.txt: SHA256 `13d7ca6e0d96a4a7aff9aee67e6aeadfa4546bde8b12504bdf969eb14e6f6a6a`.
- NeutralSmallFlankProfiles.lean.txt: SHA256 `4b18aa1c56ebc4a8ceef29f8704645fee55e06bba25b2cb39067a2848c8afa96`.
- Reused SmallFlankObstruction.lean API: SHA256 `4ef824ff5998e0ee80da9009b1d2163fc84c7257c1c4ce742dee7827b1bcb7e2`.
- Reused NineRuns.lean: SHA256 `a1a300b77df8c44e4c25b2b958e6e75a1af2530742ce2e3dbb22de1917c47da6`.
- Reused Profiles.lean: SHA256 `b9ccb20304a10c8b054e7af72767994026e6ee9e232afc645b790864d16cbb52`.

The finite relation argument is valid. In the existing ten-edge coefficient-nine table, every nonstationary edge has first-layer source low carry 1 and target high carry 1. Thus either zero side carry forces equality of the entire ProductState, retaining both temporal carry components. A preceding coefficient below 9 forces the first low outgoing carry to zero, since its incoming bit is at most 1. A following coefficient below 9 forces the preceding high outgoing carry to zero by the opposite quotient equation. These are exactly the first and second guards of the original edgeB.

For a positive run, accepted nine_chain_contract supplies the same endpoint edge to which the zero-side lemma applies. For an empty run, endpoint equality is reflexivity. The main theorem consequently rewrites the original left and right edges to the existing middle-edge endpoints and directly reuses small_flanks_four_or_fourteen_impossible. No independently selected carry state is substituted. The two spacer lengths are independently arbitrary and may both be zero.

The physical indices are correct. The left flank is at i; the first run occupies i+1 through i+a; the middle coefficient is at i+a+1; the second run occupies i+a+2 through i+a+b+1; the right flank is at i+a+b+2. The sequences u(j)=v(i+1+j) and w(j)=v(i+a+2+j) give exactly the same middle-edge input and output states. The final bound i+a+b+2<L also gives the final successor state at most L. All used v entries therefore use actual profileState, never its fallback.

The entire original profile is retained, including odd midpoint columns. The canonical adapter reuses canonical_three_nongrowth_small with all three actual no-overflow hypotheses. The ordinary196 adapter rewrites exactly orbit196(t+3), and the final exclusion is its direct contrapositive for the supplied original pattern. No claim of complete word sufficiency, first-hit existence, or an all-time P196 conclusion is introduced.

The explicit word 0,9,14,9,0 correctly demonstrates the proposed strengthening: both separate positive-nine flank tests accept its outer pairs, while the shared-product-state spacer theorem excludes the simultaneous path. No blocking mathematical or interface correction was found. Compiler and replay status remain with the owner and must be reported separately.
