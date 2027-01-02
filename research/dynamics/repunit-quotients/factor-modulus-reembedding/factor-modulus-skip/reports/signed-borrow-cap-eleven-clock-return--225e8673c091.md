# Eleven actual clocks give a second signed rank gain

Use the signed borrow-cap representation n=(X+1)10^(2p)−Y−1 from signed-borrow-cap-rank-reset. The source is the previous rank reset target of signed tape [0,0,−3,−3,…,−3,3], with rank parameter p≥10. Its exact literal decimal word is

  12 · 6^(2p−5) · 9999 · 6^(2p−6) · 72.

It has true width 4p−3. Eleven **original** reverse-add clocks, actual calendar 00101000101, give an odd target of width 4p+1 and a rank p+1 representation with exact caps

  X*=15145291 · 3^(2p−13) · 5294,
  Y*=5063 · 6^(2p−13) · 9064684.

The crossing source at age10 has width4p, X true width2p and signed coefficient tape (low first)

  [0,0,−5,0,−7,6] · 3^(2p−13) · [1,−1,3,5,4,−9,6].

Its positive U=X−R(X_mirror cap)=X−R(Y) is divisible100, and V=Y−R(X)≥0; hence the exact signed rank reset applies. Both U,V and the target identities follow alternatively by the displayed signed tape and elementary powers.

**All-parameter proof by an exact literal carry loop.** At p=10 evaluate the original eleven reverse-adds in the companion script. In every base row j, the two symmetric cuts at index10 from each end have the same ordinary carry entering the insertion: 1 when j even and the inserted digit is 6, 0 when j odd and it is 3. Pump both symmetric cuts by 2k copies of this digit, k≥0. Mirrored added digits sum12 or6 respectively, so each inserted column has the same carry in/out and emits 3 or6 respectively. A flat clock preserves the symmetric cut. On a growth clock, the high insertion shifts by one digit due to the new leading1; the verified next base digit at index10 equals the emitted scalar, so commuting the insertion across that digit restores the same symmetric cut. Thus by induction the whole eleven-row diagram is exactly valid for all k=p−10. True widths and any central digit are preserved by symmetric insertion. Safety follows because a palindrome after symmetric insertion of matching digits would imply the base row was a palindrome after removal; every base row is checked nonpal.

At age10 the two inserted digits on each side enlarge X and Y by two simultaneously, and their signed coefficient difference is 3, so the explicit crossing tape pumps exactly. The target caps above follow by the signed-reset formula. The script verifies literal values at all p=10..60 additionally, checking the base carry loop independently of these sanity samples.

This is a second rank gain, not an infinite recurrence: a further actual first crossing of this new cap class fails the simple literal reset (e.g. p10→rank11 then nine more clocks has U≡40 mod100). No all-time conclusion.
