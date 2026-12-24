# Exact A zero-tail width refinement

Status: SOURCE_COMPLETE_UNCOMPILED.

For the same second source of width K=L-1, reflection at K=2m+8 equates the tail entries at m+3 and m+4. At K=2m+9, the second tail entry is the central coefficient and must be even.

Using the existing follower0 lower bound L>=2m+9:
- tail[5,5]: L=2m+9 or L>=2m+11;
- tail[5,14]: L>=2m+10;
- tail[14,5]: L>=2m+11;
- tail[14,14]: the exact row is retained; the separately owned guarded even-prefix proof supplies its additional bound.

For follower11, the sole tail[5,9] and existing L>=2m+10 exclude the odd centre, giving L>=2m+11.

The source consumes the same Admissible row and exact survivor membership. It does not select a different canonical ancestor. The new public endpoints are tail_boundary, zero_follower_widths and eleven_follower_width, all under Direct196Overflow.AZeroTailWidth.

Existing ZeroGapAImageWidth proves a different earlier-row follower10/15 width refinement. ZeroGapASecondActual supplies the predecessor and row membership but contains no endpoint for these exact second-row tail boundaries. No inverse computation or saved orbit was regenerated.

Source SHA256: 9a160e7b87c91e04b382acdfd72f2bd33b83a8cf6e9335afc030a6b7abacb7c9. The four/one-list dependency remains the exact b93b58a6 source pending its hosted gate. No compiler, replay, axiom audit or reference mutation has been performed by this checkpoint.
