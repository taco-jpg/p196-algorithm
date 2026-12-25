# Same32/33 history for the original34 exclusion

The complete source is the sibling `Terminal34SixteenThirteenCut.lean.txt`. Independent source review passed; canonical verification remains pending. The registry preview has one module, one project 和 one endpoint. Current fixed cohorts remain unchanged.

Assume original caps 和 actual34.take3=[1,16,13] at one offset b in {0,80,160}. Every inlet below is the high carry of the SAME full original source row, obtained from the accepted actual-prefix projection.

1. Original33 is clock0, with head10 和 lower inlet1. Its head output1 forces the high quotient after its second coefficient to0. The next output16 forces the second coefficient7 和 high carry at depth2 equal1. The output13 then forces the third coefficient16 和 actual H33(3)=1. The coefficient9/inlet1 wrap is explicitly excluded by its actual output9.
2. Original32 is a moving clock1 edge with head18 和 lower inlet0. The same target33 prefix [10,7,16] forces source second p=1 or10. Its next equation forces source third6 or15. Third15 makes the final target coefficient at most15, so source third6 remains.
3. That final equation is r%10+6+k=16 with the SAME k=(r+c)/10. It forces source fourth r=9 和 actual suffix inlet c=H32(4)=1. No inlet is selected independently.
4. The actual source prefix [18,p,6,9], p=1/10, normalizes with low exit0. Accepted MovingNineTail.moving_nine_tail_dual_impossible on the actual32 edge at depth4 uses source coefficient9, L32(4)=0, H32(4)=1, 和 the SAME target H33(3)=1, giving False.

Width>=4 follows from accepted caps_width_six. Only the exterior ports use the three closed offset cases; the original scalar carry 和 full rows remain independent. The theorem has no D, C5, source40, or forward-classification premise.

Seven structural helper bodies are copied with credit from previously reviewed sources; those pending sources are not imported. The novel arithmetic uses only bounded quotient0/1 normalization 和 explicit modulo decomposition. No bounded-domain enumeration, solver, compiler, replay, cache operation, ledger mutation or ref mutation was performed.
