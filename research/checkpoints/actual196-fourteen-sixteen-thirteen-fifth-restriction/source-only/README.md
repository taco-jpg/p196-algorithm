# SAME seven-edge fifth restriction

Status: SOURCE_ONLY_UNCOMPILED.

The actual source predicate is now restricted to c=0 with Y in {9,11,12,13,14,15,16,17,18}, or c=1 with Y=9. The caller must supply c<2, width>=7 and c=1 implies Y>=9. Every original predecessor map is retained. The saved table gives either this predicate or terminal [10,9,3,14]; the existing selected-fourth theorem excludes the latter on the same terminal map.

No new inverse evaluation, native run, live reference update, or accepted proof replay. All supplied dependencies remain identified by exact source blobs. The two static decide repairs at 69181dd4 are required. Compilation and kernel checking remain outstanding; this is not a P196 resolution.
