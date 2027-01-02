# Minimal latent-stock and true-center palindrome-quotient relay

This extends the Pal4→Pal1 relay in [the previous checkpoint](../pal8-pal4-pal1-cross-role/README.md) by a genuine minimal contact with the latent alternating stock, then a one-digit change at the true center. It does not establish infinite recurrence.

For a decimal half (h), define (P_E(h)=h\operatorname{rev}(h\text{ without final digit})) and (P_O(h)=h\operatorname{rev}(h)) by concatenation, so that (10P_E) has even width and (10P_O) odd width. Both (P)'s are literal palindromes. For every integer (w\ge2), take the halves
```
h0 = 475986527 00000 7(27)^w 00000 871694
h5 = 15762370311311318 9^(2w−2) 813118690789
h9 = 143327518494496004 9^(2w−3) 4007399718109
```
The genuine trajectory of (n_0=10P_E(h_0)) has calendar **FFGGG FFFG**. At step5 its full folded raw word equals that of (10P_O(h_5)), true raw center18; at step9 its full raw word equals that of (10P_E(h_9)), with no central singleton. The three widths are (4w+52,4w+55,4w+56) respectively. The samefold representatives share their next original integer, not necessarily the current numeral. All rows through step9 (including both representatives) are nonpalindromic. In terms of finite first-hit time,
[
 H(10P_E(h_0))=5+H(10P_O(h_5))=9+H(10P_E(h_9)).
]

## Proof and selected contact

A protected stock `7(27)^w` between the two zero buffers in the Pal4 half yields the Pal1 marker `1318 9^(2w−2) 8131`. The original protected Pal1 cap by itself fails its natural FFFG palindrome-alias test at pair13. Taking exactly five original zeros before this latent stock places its initial marker at the cap boundary after FFGGG; then pair13 is13, rather than3, and its uniquely inferred palindrome digit is9 rather than −1. Taking exactly five zeros after the original stock also brings the trailing marker into contact with the true center region, repairing the exit debt. The old true center digit3 of the Pal4 palindrome now leaves a penultimate inferred digit −1 at the FFFG endpoint. Changing that single digit to4 gives the exact positive formula above.

The initial ordinary folded word is directly obtained by adjacent digit sums:
```
[4,11,12,14,17,14,11,7,9,7,0,0,0,0,7] 9^(2w)
[7,0,0,0,0,8,15,8,7,15,13]
```
The full raw word is symmetric with no extra center. The checker normalizes this full raw word with actual decimal carry, emits the final extra1 only at growth, and adds the normalized digit vector to its reverse. Runs have affine lengths (aw+b); each normalization is exact because a constant raw run stabilizes its carry after one column. The run-merger tracks every positivity bound and proves all nine clocks, exact original Bad avoidance and the two full raw equalities for every (w\ge3). Both target raw words are independently generated from their displayed palindrome halves, including the center and decimal zero append. Literal (w=2) handles the one smaller exceptional parameter; additional literal checks use (w=3,4,12,30,100).

At the new Pal1 representative the natural next FF candidate for Pal5 is blocked by its fixed prefix: the first F has `[2,10,14,12,11,9,4,14]` with inferred palindrome digit14 at index7; after FF the prefix is `[5,1,10,6,3]`, so the second inferred digit is −4. In fact this FF prefix rules out every positive trailing-zero rank (k): raw prefix integration (p_i=q_i-p_{i-k}) with zero padding gives (p_1=-4) for k1, (p_4=-2) for k2, and (p_2=10) for k≥3. The endpoint is not recursively closed. No claim is made about other macro lengths, or about returning to this Pal4 family.

Run `node check.js`. Independent exact Node replay of source blob `86e94b876f3c98382d4aeca219b361b67f5885ce` passed (symbolic threshold3, literal six cases). This is an exact arithmetic/RLE certificate, not a Lean kernel proof.
