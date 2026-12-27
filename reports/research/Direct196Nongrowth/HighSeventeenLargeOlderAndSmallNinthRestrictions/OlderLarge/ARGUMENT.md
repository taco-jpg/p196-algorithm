# Additive older large matched-phase exclusion

SOURCE_ONLY_UNCOMPILED. Existing full10/25 declarations stay literal. New older_large_matched_nine_frame_impossible has36 callers.

Frame: W/V/S low8=010, reflected8=011, X7=3+9*backX7, lowX8=backX7, SAME X growth and W/V/S nongrowth. M8=15 forces S8=17,V8=18,W8=9, then X8=6+9*backX8 and W9>=5. Reflected W9=reflected V9=0 and lowW9=0 force W9<=4.

M8=6 forces S8=13,V8=16,W8=8, then X8=5+9*backX8 and W9>=4. The same constraints give W9=4,V9=S9=M9=9. Ninth K/J frame lowK9=0,backK9=1,backJ9=0 with K->J nongrowth gives K9<=14. M8=6,M9=9 imply lowM9=lowM10=backM8=0; M->K growth gives K9=15+backM9>=15. Both alternatives are impossible.

The actual M7=12 equality only supplies this older frame. Public finite phasea699 already covers the earlier alternating3/6 interval; its old full37 exit frame60a36 is1010/0101, whereas this frame is0101/1011. No replacement phase proof or old producer was run.

Two whole builds matched. Removing the new declaration block/print restores exact R1 source9fc02b01; the old audit is a prefix. Parent35 review f8808f15 applies only to retained code. New36 peer, compilation and actual attachment are pending.
