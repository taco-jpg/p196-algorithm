# All-width restriction on two-clock GF rank renewal

Companion to README.md (analytic draft; no Lean compilation claimed).

Theorem. If a balanced contact C(r,r) undergoes a genuine G then F, and the resulting folded word admits any same-width same-next representative divisible by 10^R-1 with R>half the new width, then R=r+1 and its cap is exactly (10,9^(r-2),8), with the single central raw 18. In particular every such GF renewal has the same outgoing cap; a chain using only these two-clock contact gains is impossible.

Proof. Let the input cap be a_0,...,a_{r-1} with a_i+a_{r-1-i}=18, a_0>0. If a_0<9 there is no G. If a_0=9 and G occurs, the next folded outer sum is 10 so the next clock is G, not F. Thus a_0>9. Write b=a_0-9. The first G has new true width 2r+1, folded half (b,u_1,...,u_{r-1},18-2b), with u_i+u_{r-i}=18. This follows from the precontact G interior formula in README: the virtual high-side center incoming carry 1 changes to actual 0 at contact, but because a_{r-1}<9 the outgoing carry is unchanged; only the center changes. The new center raw 18-2b is twice the true center digit.

For a strict high rank after F the center must become digit 9. The actual incoming carry is 0 or 1, so necessarily b=5 and the incoming carry is 1. Hence a_0=14, and the intermediate folded word has outer 5 and center raw 8. The last non-9 among u is >9 (low carry reaches center 1), so the first non-9 is <9. Write k for the common prefix/suffix 9-run length of u. Let A_i be low-side incoming carries, B_i high-side outgoing reflected carries. Then A_1=0 and B_r=0 (center 8+1=9 does not carry). The outer new raw sum is 10 because B_1=0.

If k>=1, the last intermediate u entry is 9 with A_{r-1}=A_r=1 and B_{r-1}=B_r=0. Its next raw sum is 9. Consequently the central 18-run consists only of the center, and the required cap endpoint sum 10+9=18 fails.

Thus k=0, u_1<9 and u_{r-1}>9. Complement symmetry now gives A_i=1-B_{r+1-i} for 2<=i<=r: both recursions reset at the first/last non-9. Denote final folded half by v_0,...,v_r. Then
 v_0=10, v_r=18,
 v_1=2u_1+B_2,
 v_{r-1}=16-2u_1+A_{r-1}.
In particular v_{r-1}<=17 and v_1+v_{r-1}=17. For 2<=i<=r-2 the exact F formula gives v_i+v_{r-i}=18. Since v_{r-1}<18, the only possible strict rank is R=r+1, with cap length r. Its required complement relation v_i+v_{r-1-i}=18 implies v_{r-1}=8, v_1=9. Comparing the two complement relations forces v_1=...=v_{r-2}=9 (r=3 follows directly; r<=2 has no first and last non-9 pair). This proves the claimed target.

After this target, G is forced, yields balanced contact at rank r+1 with cap (1,0,9^(r-3),18,17); direct F carry recursions give successive outer pairs (2,1),(4,3),(8,7),(16,15), with complementary terminal pairs, followed by G. At that next contact, a_0=16 rather than the necessary 14. Hence GF-only rank renewals cannot iterate indefinitely. Longer variable clocks and rank <= half-width transfers remain open.

Exact decimal integer audit of all balanced contact caps for r<=8: 61,717 actual GF transitions, eight strict high-rank gains, all have the unique claimed target. This audit is corroboration, not the proof; no all-time nonpalindrome or Lean acceptance is claimed.
