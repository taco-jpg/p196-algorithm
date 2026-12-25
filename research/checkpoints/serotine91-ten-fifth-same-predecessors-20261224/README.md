# Incoming fifth-coordinate propagation for fourth10

Status: complete Lean source, UNCOMPILED. No native run or ref activation is part of this checkpoint.

For a positive ordinary orbit at time t>=5 with a supplied canonical current row of width L>=6 and first five paired coefficients [1,7,15,10,r], 6<=r<=9, this module preserves the supplied canonical rows at t-1 and t-2. It proves their first five coefficients are [10,6,9,1,r+8] and [9,16,11,9,r-2], respectively. Both actual incoming steps grow by one digit. The full 26-conjunct result also records both directions of the physical carries through coordinate4, with the next low carry at coordinate5.

The existing SamePredecessor endpoint supplies the first row's first four coefficients and carry cuts. The second edge's nongrowing alternative has prefix [5,3,4,10]. Two accepted public inverse endpoints force [2,11,11,14] and then [1,5,15,16]; accepted output support excludes the latter as a positive one-step output. This uses the actual age t-2>=3. Minimal scalar carry equations then determine the growing alternative and the two fifth coefficients. Every scalar instance uses the same canonical row and actual mirrored carry indices.

The source's private scalar and canonical extraction declarations attributed to Prefix10690Ancestry retain their exact accepted bodies. Its public inverse endpoints are called directly. There is no new predecessor census, inverse query, ordinary-orbit enumeration, or future classification.

The actual196 endpoint has no age premise: canonical uniqueness aligns the accepted numeric196_width_bounds representation with the supplied d/L, and 2*L<=t+7 together with L>=6 gives t>=5. The existential positive-orbit endpoint selects only the two canonical predecessors at their exact orbit times; it does not change the supplied current row.

Public endpoints:
- numeric_after_five
- numeric_after_five_exists
- actual196_history

The audit expands all 26 result conjuncts and every five-entry coefficient list. Dependencies are accepted, but this new target remains uncompiled and unreviewed at this source checkpoint. Root owns any later verification controller and activation. The complementary fourth11/fifth5..8 investigation is separate; R92 retains future coverage.
