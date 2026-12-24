# Actual value-ten marker through the second growth

Status: complete Lean source draft, not compiled, kernel-replayed, or imported-audited. The direct TenMarker dependency is the pending007 source19cf. This new module is outside frozen007.

## Statement

For the same actual NongrowthRun t L 4 d e, t at least110, canonical incoming g,W at t-4, its actual overflow, and the explicit e_1=e_3=0 and e_4=10 premises, retain the h,U,j supplied by FourZero13IndexFourTenMarker.

Write H_i=columnSum h U i, G_i=columnSum g W i, and E_i=columnSum e L i. The new conclusion preserves every field of that predecessor record and adds:

- The actual g terminal carry is1 and its computed successor width is L.
- G begins (10,9,0,0).
- For every 4<=i<=j, carry G i=0 and carry G (W-i)=1.
- E begins (1,0,10,0,10).
- E_i=9 for5<=i<j.
- E_j=H_j<=8 at the SAME j, with5<=j<U-4.

Both complete equalities H→G and G→E are retained, with U+1=W and W+1=L. The canonical h remains at t-5, canonical g is the supplied source at t-4, and canonical e is the supplied start in hrun at t-4+1. No final-palindrome or no-earlier-palindrome premise is added.

## Proof transport

1. Consume the exact pending TenMarker endpoint once. Its h,U,j, source prefix H=(9,9,10,9,...), actual inward carry carry H (U-4)=0, width lower bound29<=U, complete joins, first-marker bounds, source strip, and intermediate strip all remain bound to that record.

2. Apply accepted ZeroGapCarryCompletion.source_prefix_output to H. It supplies the first four computed successor coefficients (10,9,0,carry H (U-4)). The retained inward carry makes the last coefficient zero. Transport only indices0,1,2,3 through the supplied H→G equality. All are below W because U>=29 and U+1=W.

3. Use the original canonical g to obtain Admissible W G. Apply the accepted ZeroGapMarkerSecondGrowth.high_marker_output_strip directly to this actual G,W,j, using its transported prefix, neutral strip, and10<=G_j<=18. This gives the actual g carry interval, its successor prefix, neutral strip, and marker value G_j-10.

4. Transport those outputs through the complete supplied G→E equality. For the finite prefix, interior interval, and j, the required index<L is proved from j<U-4, U+1=W, and W+1=L. Then G_j=H_j+10 gives E_j=(H_j+10)-10=H_j<=8.

There is no replacement of an infinite coefficient function by a finite-width equality. The accepted generic theorem is applied to the actual intermediate coefficient function itself; its carry sequence is therefore already the correct one.

## Dependencies

| Dependency | Status at this checkpoint | Exact identity |
| --- | --- | --- |
| FourZero13IndexFourTenMarker | Pending007; no accepted007 intake bound here | source19cfba3165061de01aca7b91973025ed22cf98204cdc506baebed3752e37dd4f |
| ZeroGapMarkerSecondGrowth | Accepted original run51667518395 | source415c8d86fbf84cce949464c37cb4d472e2961ecc8c0f7807000790b54644d08d; object7677f7228ff5d35d6b41bf1de565e40d711ea0aacd9fcdde9b87c1b1a471a9f6 |
| ZeroGapCarryCompletion | Existing accepted Forward3, reused transitively | source26e32846daeaddcdb756c7d43fb174ed6aec6316399b51396521169f0db4f0e8 |
| FourZero13IndexFourTen | Accepted006 transitive dependency listed by frozen007 | sourcee06f79dd2d4e3d22514e9c7103291f9d496c6cb30f3b27f8dffc27bd28098572; object1e164bcf956f3805eec02132655c156e524ed8df545774dd7a5732b1589d2717 |

R90's accepted SecondGrowth intake is2513e3a32d35f633cd93cb718660db72a703525b339032f12528f413c72a4688. The draft uses its high_marker_output_strip API; it does not reprove either generic second-growth theorem.

Forward3 and the complete H→G join supply the needed G prefix, so no additional FourEntryPrefix recovery was needed.

## Scope and verification boundary

This is an actual finite-history transport with explicit zero13/value-ten premises. It does not assert actual occurrence, eliminate the branch, or resolve P196. The separate scalar LowMarkerExit predicate and any actual-path-to-port implication are outside this module.

The single new endpoint still requires native elaboration, official SAME-object replay, and its imported axiom audit in a later gate after its pending direct dependency is accepted. No source or control in frozen007 was changed.
