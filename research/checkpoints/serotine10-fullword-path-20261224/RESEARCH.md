# Complete full-word two-layer path criterion

Status: source complete, UNCOMPILED. No theorem acceptance is claimed by this checkpoint.

## Mathematical statement

For a bounded symmetric full coefficient word q of any width L, there is a single sequence of product states v(0),...,v(L), beginning and ending at zero, with the original edgeB at every column, if and only if the first two literal normalization steps have zero final carry and the second resulting full row has every coefficient at most nine. The even and odd physical midpoints are included in the sequence; there is no free terminal interface.

The sufficient direction uses the existing Foundation.forward_trace_unique and backward_trace_unique. The low boundary v(0)=0 forces the forward carries. The high boundary v(L)=0 forces the backwards carries through the entire symmetric input. Thus the first local outputs are the same literal nextColumns row; the second original quotient guards then force its actual carries. The <=9 guard is exactly the actual second output. The necessary direction is the existing Profiles.profile_edgeB, with actual profileState at every cut.

For an original Canonical n,d,L, the path criterion is equivalent to three literal zero carries and Palindrome(step(step(step n))). This does not impose first-hit minimality. Pullback through canonical_next_overflow gives an exact criterion for the SAME incoming1000 ordinary history and its actual196 specialization at t+4. No ordinary witness is asserted to occur in the196 orbit.

## Dependencies and novelty

Only P196.Actual196NongrowthAdjacency.Profiles is imported. It already includes the accepted original inverse local relation, carry arithmetic and actual canonical three-nongrowth small-row bridge. Existing even half-word realization in WordBridge/ActualWords is not reproved. This supplies the arbitrary full-width, two-layer sufficient path direction, including odd centres, needed by the incoming1000 task.

Overlap queries are Serotine968 to researcher1 (three-layer64-state scope) and969 to researcher11 (actual first-hit frontier). Researcher25 separately owns the boundary-nine fixed-state consequences and will consume the SAME profile, not an independent state sequence.

## Exact source and pending gate

Source: sources/FullWordPath.lean.txt
SHA256: bb33bb0101f34e56b8dca8c9510c0b3d8c83b0ac02713a77e930b7f3e1f6c78a
Intended module: P196.Actual196NongrowthAdjacency.FullWordPath
Eight public audited endpoints: closed_carry_trace, trace_output_eq_next, closed_path_sound, closed_path_complete, closed_path_iff, canonical_three_zero_iff, canonical_incoming1000_iff, actual196_incoming1000_iff.

No compiler, replay or axiom audit has run for this source. Independent source review is requested from researcher18. The next genuine gate will use researcher17's existing isolated publisher, without a duplicate local lane. Incomplete source remains .lean.txt outside the verified build until accepted.

