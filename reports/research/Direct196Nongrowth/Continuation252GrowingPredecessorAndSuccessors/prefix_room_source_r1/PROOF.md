# Same-frame retained-prefix room

The accepted Growing17 endpoint fixes F(v..v+2)=(7,9,10), low carries (0,0,1), and reflected carries (0,1,1). The retained r=6 F prefixes are exactly [18,7 or16,4 or13,5 or14,8 or17]. This source projects that existing table and preserves the same v.

The first five F entries contain neither9 nor10. The9 at v+1 gives v>=4, and the7 at v excludes v=4; hence v>=5. The zero-overflow API independently derives v+2<F. Reflecting the10 across the F-width and excluding all first-five positions gives v+7<F.

With A(v)=11, delayed growing emission and the two preceding column equations force F(v-1)=4+9*carry_F(v), with matching previous reflected carry. The off-diagonal bit cases would require either output>=14 or output+10<=4. Thus the previous F entry is4 or13. At v=5 that contradicts the retained F(4)=8 or17, so v>=6.

The actual consumer takes the original current six-value prefix, derives Clock0111 using internally chosen canonical b/e rows, retains the supplied canonical F/A witnesses, and derives their pointwise successor relation by the accepted representation APIs. No F-prefix premise is added to this actual interface. The result is a location restriction, not an exclusion of every interior occurrence.

New native executions:0. Original-provider acquisitions:0. Ref mutations:0. The two new modules are SOURCE_ONLY_NATIVE_PENDING.
