# Complete B second-predecessor terminal contract

Source: lean/P196/Direct196Overflow/ZeroGapBFull.lean
Blob:a2156b730484a31573297ff28c338d7ecdcb90c2
Status: source draft; independent semantic review PASS61fa40b17cecaf3fc0ce882b4f0923c008c913a0; compilation pending parent gate.
Endpoints: full_word_contract; actual196_full_second_contract.

The existing ZeroGapBSecond.language includes all four terminal suffixes of its exact nine-run grammar. At a complete admissible source width m+4, the actual coefficient word starts[2,17]. Reflection forces its last two coefficients to be[17,2]. Of the four existing suffixes, only state11 has this suffix. Thus the middle run starts AND ends at state11.

The proof reuses RegularInverse.Run on exactly ZeroGapBSecond.edges. It does not introduce a different inverse graph. The middle has lengthm and retains every actual reflection equation v[i]=v[m-1-i]. The necessary loop structure therefore has repeated blocks14,9^a,4,4,9^b,14, with the overall middle still symmetric. The source endpoint proves the exact run/centre contract; this descriptive block notation is not a separate newly formalized decomposition theorem.

The ordinary consumer invokes ZeroGapBSecondActual.previous_two_B_prefixes for the SAME actual source. It retains canonical orbit(196,t-2), the full widthm+4, its actual zero carry, evenm, and the full exact word[2,17]++v++[17,2]. It does not assume an arbitrary accepted symbolic prefix is realizable and does not derive an ancestry-depth bound.

This contract distinguishes complete B from nonfull B, whose longer-width prefix-language reasoning remains in the parent's separate backward-fit/time bridge. No inverse layer, fixed-width graph, trajectory scan, or automaton census was run.
