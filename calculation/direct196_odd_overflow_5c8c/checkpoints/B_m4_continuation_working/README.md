# Saved working frontiers

COMPUTATIONAL_ONLY; P196 UNDECIDED. This checkpoint preserves actual ordered distinct state vectors and the original reproducer for unfinished work.

The m=4 sixteen-row growth001000 means [0,0,0,1,1,0,0,0,1,0,0,0,1,0,0,0]. Fixed outputs[11,11,0,0,0,0,11,11] have complete frontier counts8,64,152,968,7472,3908,7348,6024. Subsequent arbitrary binary columns have complete union counts20576,21208,17352,13040,44304,14138,11258,11416,85936,194824 for depths1–10.

Depth11 output0 hit the300000-state cap after191029 complete parents of194824. The retained set may contain part of the next parent. Output11 completed with262114 states. Their562114 union is PARTIAL, not a universal transition or exclusion.

Resume output0 from the complete ordered depth10 dataset, retaining the300000 saved successors, at begin=191029. Recompute the interrupted parent and deduplicate. The original bounds were maxStates=300000,maxChoices=30000000. No further blind expansion was performed; a stronger actual-row constraint is preferable. These are local product states, not full canonical orbits or P196 counterexamples.

The nongrowing nine-row diagnostic refutes the earlier proposed all-gap shortcut: exactm6 has148 zero-frontier states,254 first-return states and216 complete-return states. Those sets are saved. The m25/m26 zero sets preserve the later observed two-cycle context; no all-gap Lean theorem is claimed.

Separate010001 complete counts16,64,128,160,1664,1248,1808,0 are already preserved at0da622e6f2152cb5c9df8244747e4806be7b65d1 under checkpoints/B_m4_010001_empty_return. Its full2 source662f6e339b19b19ea9aa3c84a93a26c381bb9abb remains source-only pending review and compilation.

data_index.json lists18 datasets,1036576 ordered vectors. Decode each part separately with state_codec.js, then concatenate parts in order. Each part resets the previous word; a base64-alphabet prefix-length character is followed by the new suffix and LF. Characters encode original started-state codes64..107. Every part was round-trip checked. original_transducer.js and product_frontier.js are the actual unchanged transition factory and finite enumerator. summary.json retains complete/capped statuses. Path multiplicities and complete input witnesses are not part of these state sets.

No Lean build, native original evidence acquisition, ref mutation or workflow activation occurs here. Lean proof candidates and native controls remain in their separate referenced packets.
