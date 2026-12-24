# r304 symmetric zero insertion — interrupted draft checkpoint

Status: source-only continuation. No new endpoint in this checkpoint has completed compilation, independent kernel replay, or an axiom audit. The accepted r304 trace remains unchanged.

## Exact saved data

Input commit eb65e8cc8802b2bbb9df17edad55d55442a9a030; input SHA256 b8d6b7aba4c0870919304b4be84bd40e6582afcc9b87bb2deb243bb0375bf544. The bounded scan of the supplied 491 rows finds, for every source h<490, lo≤256 和 258≤hi. All recorded widths are at least618. The final h490 gap is(257,258); the two-source-zero premise deliberately does not extend to this target.

## Candidate transport

For p=257, delta=d, width L, define A=n mod10^p, B=(n div10^p) mod10^(L−2p), C=n div10^(L−p). The proposed numeral is A+10^(p+d)B+10^(L−p+2d)C. B is the bounded middle slice.

Accepted phase16_value at r304 has L618, A2566927, B585455585*10^47, C1818666300*10^247. Insertion gives exactly phase16_value at r304+d.

The paired implementation is the separately owned ZeroPadding.symmetricPad q L p d = ZeroInsertion.insertZeros (ZeroInsertion.insertZeros q p d) (L−p+d) d.

Source q(p−1)=q p=0 resets the actual carries at p 和 L−p. With overflow1, the symmetric target upper cut moves from L−p to L+1−p. The output digit at old L−p is0, so shifting the inserted zero run across it leaves the normalized word unchanged. This argument is preliminary until the separate generic ZeroPadding proof is accepted.

## Owned sources

PaddingBounds uses the saved fields 和 accepted zero_gap_trajectory to derive actual model zeros at256 和257. PaddingInitial reuses balanced_phase 和 row_pairs to establish the exact phase16 paired-word identity. PaddingTransport is the full induction draft for all d 和 h≤490, relating actual iterPairs at r304+d to symmetric padding of the accepted r304 model. Its generic transition APIs are owned by lean_environment. Root owns the deterministic gap transport 和 eventual-threshold potential consumer.

## Interruption recovery

The two bounded compiler attempts ended with signal9 near the executor disconnection, without a Lean diagnostic. No cause beyond the observed evidence is asserted. observation.json records the transcript-observed fields; it is explicitly not an original full receipt. Recover the full original receipts 和 dependency snapshots from the local paths before recording any later acceptance.

The exact three source SHA256 values match the last observed local bytes. No accepted source, object, verifier, toolchain, or replay ledger was changed. No branch/ref is updated by this checkpoint.
