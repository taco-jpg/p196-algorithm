# Coupled actual residual selection

Status: source-only, uncompiled. Independent peer and all native gates remain pending.

For a nongrowing image [10,12,9q,7+b+9r] with b,q,r bits, the original NgCell inverse gives source [5,6,4q,10q+(7+b+9r)/2], lower carries [0,0,0,0,q], and reverse carries [0,0,0,q,(7+b+9r)%2]. This is a direct composition of the original ng_cell, ng_old_inverse, and ng_zero_zero_nine_bit contracts.

For an actual canonical row at t≥4 and width L≥5, select its original previous_columns witness. The accepted ten_twelve_forward_nongrowing theorem forces mode0, hence the same predecessor width L. Preserve this witness and its full inverse.

If q=0, the selected source has [5,6,0,w] with w≤8, contradicting the original actual_five_six_zero_small_impossible. Therefore q=1. If r=1, its fourth entry is18, contradicting original actual_five_six_four_eighteen_impossible. Therefore r=0. If b=1, the original current row starts[10,12,9,8], contradicting original actual_ten_twelve_nine_eight_impossible. Thus b=0.

The conclusion retains exactly the selected actual predecessor, its canonical clock, width, map, mode, all three input bits, the original image, and full lower/reverse ports. It does not exclude the remaining fifth-column family[10,12,9,7,4+9z]; that separate obligation belongs to M191. No accepted exclusion is reproved.
