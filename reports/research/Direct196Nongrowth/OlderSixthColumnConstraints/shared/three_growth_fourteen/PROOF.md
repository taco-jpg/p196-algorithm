# Shared sixth-column constraint for three growing steps

SOURCE_ONLY_UNCOMPILED. The generic source retains17 explicit arguments 和 the SAME F→A→E joins. The final output is the actual nextColumns E at index5.

The growing emission at index5 is (q5+c5) mod10 + (q4+b5) mod10. Since E4=4, its low carry at5 is0. Current D5=14 forces E5=9, because the second digit is4 or5 和 each digit is at most9.

Since A4=13, its low carry at5 is1. The SAME growing A→E equation, E5=9, 和 the actual reflected-carry recurrence leave A5=5 or14. F4=8 or17 guarantees the delayed high F digit is at least7, so the SAME F→A emission has A5≥7. Therefore A5=14.

Finally, F4=8 gives low carry5=0 和 F4=17 gives low carry5=1. In each case the SAME F→A emission with A5=14 和 the actual reflected-carry recurrence force F5=6 or15.

The128-row supplementary arithmetic calculation checks these local equations. The separate five-edge necessary-prefix calculation gives eight prefix chains per retained r=6 family. First H5∈{11,13}, middle H5∈{6,8}, third H5∈{11,13}; A5=14,E5=9,F5∈{6,15} throughout. These prefix paths do not assert a realizable complete word or an actual196 occurrence.

The generic theorem is a shared supplier for the first 和 third r=6 branches. Its caller must derive F4∈{8,17},A4=13,E4=4 from the retained SAME canonical rows 和 current D5=14. Those conditions are not inserted silently into the full24 first-five domain.
