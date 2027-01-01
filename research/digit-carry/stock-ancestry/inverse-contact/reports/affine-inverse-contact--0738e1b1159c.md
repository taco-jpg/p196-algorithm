# Exact inverse contact: independent four-stock timer ancestry (2026-12-31)

**Status: no decimal Lychrel existence proof.** All newly generated Lean files are SOURCE_ONLY / NOT COMPILED. This checkpoint establishes arithmetic finite ancestry constructions with unbounded stock parameters, and exact inverse obstructions for the particular source families obtained. It does not establish an indefinitely repeatable forward or backward macro. It uses the original decimal carry equations, not a modified reverse-add process.

## 1. Exact all-width calendar cover

Target the genuine even P53 timer of the preceding affine-contact checkpoint:
`P0 9^U W0 18^H Wr 9^V Wc 0^Z`, with U,V>=15, H>=13, Z>=7 independently. Fixed words are copied into the standalone JS replay.

For an ordinary source paired coefficient q in [0,18], at a cut use low incoming carry l, high outgoing carry h and choose the next high incoming carry j, all bits. Require floor((q+j)/10)=h. Put L=(q+l)%10, H=(q+j)%10, next low carry floor((q+l)/10). F (nongrowth) emits L+H. G (growth) emits L+p with the pending high digit p; its next pending digit is H. Initial carries are l=0,h=g, and p=1 for G. The source leading pair coefficient must be positive in every layer. These rules are just the two-ended digit-by-digit addition equations, hence a path satisfying the terminal equations represents actual decimal arithmetic.

For a T-clock calendar scan the Cartesian product of the layer states; run the inverse of each target column backward across the layers. If the target has m pairs and parity pT (1 odd), the initial parity is p0=(pT+sum(g)) mod 2 and k=floor((p0+sum(g))/2). Scan the first m-k pairs. At the genuine terminal, an even source requires l=h; F emits no center, G emits the pending p as the actual center digit. For an odd source with actual center digit c in [0,9], require floor((2c+l)/10)=h. F emits center (2c+l)%10; G emits extra pair (2c+l)%10+p and no center. Feed the extra pairs through later layers before checking their own terminals. Match the final k pairs and the actual final center. This is a finite exact existence test in the paired-word representation, including true width parity. Every accepted word is realizable by splitting each pair coefficient into digits in [0,9], choosing a positive leading digit; the carry equations ensure its actual successor word.

For each homogeneous target stock, propagate the reachable subset by the same letter transition. When a subset repeats, all future subsets repeat by determinism. The transient lengths are singleton cells (period 0), the recurrent lengths are arithmetic progressions (positive period). Taking the sequential product of these partitions covers the four independent length domains disjointly. A budget exception is explicitly not a mathematical exclusion. The replay checks exact integer state packing. The finite test establishes the following reported conclusions at the source/arithmetic level, not in a Lean kernel.

The timer's unique viable calendars at depths 1 through 8 (oldest first) are:
0, 00, 000, 1000, 01000, 001000, 0001000, 10001000 (0=F,1=G).
All parameter cells at depth 8 admit GFFF GFFF; 30 disjoint residue cells, two accepted terminal product states each. The competing calendar FFFF GFFF is excluded. The shorter calendars not ending in a viable suffix are excluded by restriction to the corresponding suffix. This is a calendar cover, not an all-time safety or recurrence result.

Replays and exact outputs:
- timer_inverse_cover.js / timer_inverse_cover.json (f15142f8e6789ff4ef54df93c60c9df8242afbc8 / 17eaae3d7e8280d119f1dc18721259f95791c361)
- timer_inverse_suffix_tree.js / timer_inverse_suffix_tree.json (2fc91232ef8f3e9c692d10ffa614468958edadfc / f60d65e0ab2d6098e27f7082fa38a24525bb0806)
- timer_inverse_depth8.json (ae4be8a6715a0e82c6a50eefb316ab7f281aa84d). Run the suffix-tree script with argument 8 for the full depth-eight analysis.

## 2. Four independent nine stocks, eight actual clocks

At the base timer parameters (15,13,15,7), inverse synthesis found four simultaneous product-state self loops at paired cuts [60,125,190,252]. Each inserted letter is 9 in the oldest word; the target inserted letters are [9,18,9,0]. U and V remain nine. H becomes eighteen at clock 4, Z becomes zero at clock 1. For every independently chosen number of extra traversals at each cut, identical ports including pending high digits hold across the inserted block, leaving fixed head and true center untouched. Induction on the number of traversals proves the finite path for arbitrary nonnegative increments, not just for tested lengths. Each base row has an odd paired coefficient, invariant under the insertions, proving nonpalindromicity of the finite family. Direct BigInt reverse-and-add independently checks 54 integer rows for six extension tuples.

The arbitrary eight-clock source has even center, maximal nine lengths [2,1,3,8] and fixed caps of lengths [58,64,62,57]. All-width inverse testing shows a predecessor of length 2 clocks exists, but none of length 3. G fails on fixed prefix [10,4,7,5,4,6,3]; GF fails on [10,4]; FFF fails on [10,4,7,5,4,6,3,5,2]; GFF fails on [10,4,7]. Any longer history would have a three-clock suffix. Thus the particular synthesized source family cannot recur at positive times >=3; this is not an exclusion of other eight-clock ancestors.

Files:
- timer_ancestral_stock_witness.js / timer_ancestral_stock_witness.json (2c121412aaa5692042476e548e1ba8cc5858765c / 3299cc781c4574e1a0d9e2b4dd93d54f58ae2854)
- all_nine_ancestor_inverse.js / all_nine_ancestor_inverse.json (e46f613207ba8b482ffefd7a5efe36d6c32f9177 / 6de702df6dc7fa90e43bc9292994c57257ec6a5c)
- all_nine_ancestor_head_obstruction.json (788bd34d4f2196fe4826b6c003944042567f028f)
- FourNineTimerAncestor.lean (9b4e3ec30e01d430bf2b40555b5cadd7e7e352dc), draft; generate_lean_ancestor.js (73540ff0902364897df3fa9fcbe1b9eecd3731ab). 245 exact arithmetic checks. Original MultiwallCutMacro.Valid/step_of_valid and SafePath are used; one extra base cell at each cut allows reuse of the original qAt-based interface. No new axioms or forbidden tactics are intentionally introduced.

## 3. Pivot: periodic exterior and eleven-clock exact ancestry

An unrestricted search for an eleven-clock ancestry FFFGFFFGFFF with four old nine loops stopped at the 400001-visit budget (deepest cut 76). No negative conclusion follows.

Then locked the first 60 paired columns, and all layered cut ports there, to the actual previous thick-timer history at (U,H,V,Z)=(15,19,15,10), phases 13..24. This fixes the genuine periodic exterior, rather than simply picking a low-width head. Exact inverse synthesis succeeded at 434655 visits.

The new source is even with 255 pairs, cap lengths [52,64,65,61], maximal nine base lengths [8,1,0,1], fixed three-pair terminal [14,16,17]. V has zero base length; its insertion is at an actual valid cut. The target is the original even timer with base lengths (15,13,15,7). The independent extension coordinates again correspond to cuts [60,125,190,252].

Oldest through latest insertions:
- U: 9 at every row.
- H: 9 at rows 0..6, 18 at rows 7..11.
- V: 9 at every row.
- Z: 9 at rows 0..3, 0 at rows 4..11.
Actual middle digit is absent at rows 0..3 and 8..11, and 0 at rows 4..7. All four parameters are arbitrary nonnegative integers. The same exact loop-pumping argument applies; 72 direct original-integer row checks (six parameter tuples) passed, including a nonpalindrome check for every row. This supplies an independently controllable staggered birth of both extreme stocks, from homogeneous nine stocks, behind a genuine periodic head. The new Lean draft adds one actual loop cell at each cut, so the padded cuts are [60,126,192,255]; its generator performed 335 exact arithmetic checks. It uses actual CompleteStep and SafePath, with the doubled center coefficient, and is uncompiled.

However, exact inverse testing on the entire new source family shows BOTH single-clock calendars impossible. F fails immediately on the odd first pair coefficient 1; G fails in the interior despite the periodic exterior. The G failure at minimal U occurs at zero-based pair index 68; the full subset-periodicity replay covers all four stock lengths, including the zero-length base V. The source family is rootless. This demonstrates why periodic-head constraints alone are insufficient: the true internal inverse interface must also close. It does not rule out alternative witnesses to the same target.

Files:
- timer_deeper_ancestor_search.js / .json (b4a603ec36d1e5203126e7a7da8e790677f41d3c / 57cf0d58e21e43bb666df9501fd30c22994bfd93)
- periodic_head_deeper_ancestor.js / .json (702029c3ca04e259806d58b6b0893c029ea04a53 / 0761aa54a86cde959f91f6cf50b73c684dc5a742)
- ElevenClockFourNineAncestor.lean (d05d277ed7d9da60b35ed83405790cd44481fe95), draft. Generator is the same leanDraft function as above with module/namespace name replaced and eleven-clock JSON as input.
- eleven_clock_source_inverse.js / .json (0462d8dfcf4d0bf458449a82c5bb93e0f225d857 / 76ce5b25fcf43079bc30a7afde2ce2cc219abd06)

## 4. Decisive next gate

Do not repeat the arbitrary witness search or merely increase a bounded digit scan. Require the chosen internal source caps to themselves admit a physical older macro in the synthesis (joint layered inverse constraints), or derive a contact-to-contact forward return. In an inverse construction, the actual target widths must admit arbitrary safe depths from a *uniformly bounded* finite set of roots, e.g. through a closed backward family that consumes width down to a bounded base. Infinite pigeonhole then produces an actual finite seed with unbounded safe forward depth, which is all-time safe by determinism. Arbitrarily deep ancestry without bounded roots does not establish existence. The present rootless families cannot supply such closure. The four independent stock lengths and two staggered physical births are useful only as components of a future recurrent construction.

Lean 4.19.0 and lake unavailable locally; no new kernel verification performed. Serotine registration rejected at agent capacity; no existing agent displaced. The original operation and definitions remain unchanged. No existence or 196 claim.
