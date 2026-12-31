# Original D9 repairs, earlier refinement, and full-word coupling refutation

Original run [52912166654](https://github.com/taco-jpg/p196-algorithm/actions/runs/52912166654), attempt1, job163811980909, activated at3e68916922dc07ffa5b66c21004253f99dcdffa0. Frozen manifest433af94ab34c014bb4475bbf4f851d38c169c502.

**Three FULL PASS modules, one original compilation rejection, five verified public theorem audits.** Each selected source entered once. Compilation uses Lean4.19.0; each PASS also has the official SAME-object checker and independent imported ordered axiom audit.

| Exact source | Original result | Compile / checker / imported audit seconds | Receipt |
| --- | --- | --- | --- |
| 239cbee51bb920a39ffac7c695b673f30dc69080 | FULL PASS | 0.8637 / 0.3332 / 0.1883 | 891aaad6856b1ba1630d3d74fe1eed5d6139209b |
| 39d7fc447fe2c99b960ca0c6bfdaae9aefcc76fe | COMPILE REJECTED | 0.6686 | 5fd2d020d19cd16e1a33a7d7d33d463b6cc37489 |
| 89dfc699224b9d80879a0dfa897c23687ef4bc25 | FULL PASS | 1.2705 / 0.7187 / 0.2184 | 98368f8d72fd1f5bbff69b4c465c75b9a4c38013 |
| acfe34c3bb90c6783c60dcf99b89d00543965bb9 | FULL PASS | 0.4984 / 0.3681 / 0.1684 | d5d18d0e899fab1a5598531d3f9b2f749e79f750 |

## Full-word local coupling is consistent

Module `P196.UniformCapLeftTailDynamics.RootEightB581DSourceNineLateCouplingGoal`, exact sourceacfe34c3bb90c6783c60dcf99b89d00543965bb9, proves:

- `UniformCapLeftTailDynamics.B581DSourceNineLateCouplingGoal.full_word_coupling_witness`
- `UniformCapLeftTailDynamics.B581DSourceNineLateCouplingGoal.all_width_impossibility_refuted`

Both reports contain only propext. The exact original object has305000 bytes, SHA256db9fc4af7995de0e9f75fd0e5e957ed66e02b3ccbb1d1daac22034c36e4e6748.

The unchanged31-field CoupledWords predicate includes the source head4, Terminal16State(T++[10,13])2, complete phase42/44/46/48/50/52 maps, the literal terminal borders, all stated bounds, and the forward/reverse carry conditions. Its explicit witness is:

| Word | Complete coefficients |
| --- | --- |
| T | [4,3,2,3,3,1,5] |
| A | [14,10,10,12,8,4] |
| P | [3,0,1,3,4,7,13,16] |
| Z | [13,7,2,8,14,14,13,12,10] |
| H | [15,12,10,12,8,1,9,14,8] |
| U | [13,8,9,8,7,13,11,12,17,16] |
| V | [17,15,17,16,13,13,11,10,13,12] |

The source terminal state has the explicit preimageF=[11,1,10,11,10,0,14,14,8], inlet0 and padding3. Every equality and bound is in the checked Lean proof. This refutes exactly the local AllWidthImpossibility proposition. It supplies no ReturningLeftCap, First228 or decimal196 orbit membership; P196 remains OPEN. Earlier original history cannot be discarded when trying to exclude the D/source9 arm.

## Other verified results

The repaired late obstruction239c proves that the particular short wordQ49=[7,8,12,15,12,10,7,5,4] cannot satisfy the complete SevenEightLeadingTrace. Its phase52 scan ends in5, contradicting the retained terminal10. The sole audit has only propext. It excludes that exact short word, not every D9 word.

The raw89df module proves `phase38_state_six_head_ten_source_eight` and `phase36_state_five_target_eight_source_cases` in namespace `UniformCapLeftTailDynamics.B581DSourceNinePhaseThirtySevenHeadEight`. It retains the complete earlier maps and distinguishes the normal source10 and literal excess15 alternatives. Both audits use only propext, Classical.choice, Quot.sound.

## Measured rejection and exact successor

Extended source39d7fc447fe2c99b960ca0c6bfdaae9aefcc76fe failed original compilation at180:6. After unfolding EightLeadingRows, Lean still could not synthesize Decidable for its full ten-row disjunction. Exact stdout5c2068bfb06350d70661aabffe8afb19adb94ced is preserved. The whole module is rejected, has no object, and never entered the checker or imported-audit stages.

Fresh successor281dca757ba3e7d6f45d54ecc1bd4d1fa8f186f7 explicitly selects the eighth disjunct with seven Or.inr, one Or.inl and seven closed leaf proofs. It changes no statement, complete map, port, bound, concrete word or audit. Its inverse delta and original failure are in continuation/EXTENDED_ROW_REPAIR_HISTORY.json; independent peerbca3d15bbc74fc99c0696ef0cd963c04ba58eca7 is closed. The successor remains SOURCE_ONLY_NOT_COMPILED until its own fresh entry.

## Original-history continuation

The phase30/32/34 join c74d7fda8caab9d9ff52e7b3620ef0a65d4b7742 /ef8b458812e2cce4341634a10ac3480662292e60 has independent peer5b872a6aac04f0d3cb8d2b3958126b1ffb6822ee. Its new source9 closure3de69c989f713840218d7761fe50b0b95287b0a8 /a4f0c1b2e5fc6c9149f5668c81752fec5b47fdfd has independent peerb658b31bfc374ff372f424e7bda337f25e597272. These complete Lean sources are preserved as source-only continuations.

The closure candidate uses the SAME earlier phase30 map: its source begins8+s with reverse1=0, so its first aligned coefficient lies16..18 and its target head is at least15. That target cannot have reverse0=0, while the phase32/34 join forces exactly that reverse0 condition. The actual adapter derives both ports under the unchanged original caller guards. It is not an established original-guard theorem until the entire import chain has passed verification.

The full40-field D record does not supply an exhaustive source-head9-or10 partition. Combining only source9 and source10 exclusions therefore does not close all D. No such closure is claimed.

## Durable evidence

The results directory is the exact original subtreeb4b2b03ba8ba6c6d870eebdedd1ae98f2f01990f from final checkpoint977b9928cf8b4f6cdc1cd969a88d5373ddd06b33, tag evidence/ffba-d9-repairs-raw-refutation-fresh01-52912166654-0008. Final STATE6b9856a4d135ad619177d918fad5226e3afda841 is preserved unchanged.

Complete reconciliation3e2851ffa6d12c8fa2f61dcb05af2ee6802e5c22 has101067 bytes, SHA256438f3d93fb77328b1f75d781fcd815983dac890bf455396c118f4134838fd067. It binds206 successful checks, all original stage streams,11 artifact metadata records,343 copied project pairs and1471 standard objects. Provider compilation and replay counts are0. The immutable source comments retain their historical preparation labels; this ledger and the original receipts record actual verification status.
