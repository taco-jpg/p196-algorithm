# Four-step antecedent obstruction: outage recovery record

This file preserves the mathematical argument and exact identifiers that survived the host interruption. The two new modules had passed their local native gates, as recorded in ANTECEDENT_OUTAGE_RECOVERY.json, but their actual source, object, audit and complete log bytes were not uploaded. This recovery commit does not claim to contain those missing bodies. Their independent review remained pending. Exact recovery must match the recorded SHA256 values.

## Recorded Lean statements

The raw theorem has exactly three inputs: q, N and Admissible N q. It excludes Prefix (iterPairs q N 4).2 (iterPairs q N 4).1 14 8 9. Prefix here includes width at least three and the three active column equalities. There is no extra initial-width assumption.

The supplied literal196 theorem has exactly five inputs: t, L, d, 4 <= t and Canonical (orbit 196 t) d L. It excludes Prefix (columnSum d L) L 14 8 9. No first-hit premise or selected seed appears.

## Mathematical chain implemented before interruption

The same four physical rows are pulled backwards:
1. A successor prefix [14,8,9] forces a nongrowing predecessor prefix [7,4,4].
2. A successor prefix [7,4,4] forces a nongrowing predecessor prefix [3,12,1].
3. A successor prefix [3,12,1] forces a nongrowing predecessor whose first two columns are [1,16].
4. Every physical output beginning with1 has second column at most10. This contradicts16.

The inverse proofs retain the actual reflected carry transition at every involved index. The first uses the already accepted even no-overflow inverse at indices0 and1. In the second, retaining the reflected index1 equation excludes the otherwise spurious source second7 and forces12. In the third, the growing alternative would force source head12 and second18, whose delayed next contribution is at least8, contradicting output third1.

For the final head1 bound, a nongrowing output has outer column at least2, so the predecessor must grow. Its outer source is10 and the leading delayed contribution is at most1; the output second is therefore at most10. The accepted prefix symmetry and input-width lemmas derive every small-width bound needed by the unrolled four-row argument.

The literal196 attachment chooses a canonical representative at time t-4, applies the accepted four-step iterPairs representation, uses (t-4)+4=t, and transfers all active columns to the supplied d by canonical uniqueness. It neither identifies function tails beyond the active width nor assumes a separate column-map premise.

## Preserved failed attempt and repair

The first raw compilation failed at an omega step attempting to infer source second18 directly from a modulus expression for the leading delayed digit. The saved failed-source SHA256 is bc61624f65344328cf6e6c8a97bb10f47ba9ccd6dfc60cb5f7a5f8ca65debbde. The proof-only repair introduces the explicit equality

    extended q N (N-1) = 2 + carry q (N-1)

before rewriting the first emission equation. The public theorem was unchanged. The resulting source hash is1925f54a9fbef010633d410349aea267502e30db71b22c0f2b1a1049acd9a29c. Complete old source/log bodies remain inaccessible, so this paragraph is a retained description rather than a replacement for the original failure receipt.

## Corrected next precursor: preliminary only

The proposed application starts from a same-row U prefix [11,7,17] or [11,7,18]. Its immediate predecessor is expected to be nongrowing Q=[5,13,18]. A further physical predecessor B of Q is expected to have one of two joined possibilities:

- Nongrowing B=[2,16,18], with reflected carry at the third boundary equal to1.
- Growing B=[14,8,9], with the corresponding reflected carry equal to1.

The earlier suggested nongrowing B=[2,16,8] is **invalid**. The second-column equation with B1=16 and reflected first carry1 gives B.back2=1. But B2=8 and the next carry at most1 would give B.back2=(8+B.back3)/10=0. Dropping this joined carry condition created the false branch.

No Lean source or native verification of this complete precursor cover had been performed before the outage. If the cover is later formalized and U is an actual row of age at least6, then B has age at least4, so the recorded four-age obstruction should remove the growing alternative. This would force a particular incoming phase; it would not exclude the entire U third17/18 arm or resolve P196.

Manager599 owns the separate [5,3,11/15] ancestor-cut direction. It is not part of this packet.

## Recovery boundaries

The prior durable mathematical checkpoint is ab6739be6bc258900b253db1e64a36daa16e0ded on draft PR516. It contains the scalar obstruction showing every one of the eight source-third cases survives the previously accepted scalar terminal cuts. That result remains intact.

No accepted provider was rerun. No new raw object is inferred from a source hash. No manuscript argument is promoted to an available checked Lean module. The missing source/object/audit/log bytes must be restored or recovered before downstream agents can import the four-age modules.
