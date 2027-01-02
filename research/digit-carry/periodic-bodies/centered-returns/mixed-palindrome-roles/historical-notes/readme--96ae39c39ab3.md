# Centered period-three body for mixed palindrome quotient roles

This is a conditional local body for the corrected seven-clock FFG FG FG palindrome-quotient role cycle [Pal4→Pal7→Pal6→Pal4](../mixed-palindrome-quotient-role-returns/README.md). It does **not** establish the compatible exterior, finite starting seed, or all-time nonpalindromicity.

Start the period-three ordinary raw motif `[9,0,9]` at absolute spatial phase0. Its unique periodic integrated palindrome digits are `[0,0,9]` (ordinary raw (q_i=p_i+p_{i-1})). Normalize at each local clock with the exact periodic carry in each direction. Every intermediate raw motif has a strict value different from9, so the two directed one-bit cyclic carry paths are unique. The low and high emitted digits give F by (q'_i=\ell_i^\mathrm{digit}+h_i^\mathrm{digit}) and G by (q'_i=\ell_i^\mathrm{digit}+h_{i-1}^\mathrm{digit}); the preceding high digit is the actual delay at a growth cut.

Repeat the seven-clock calendar eight times. At every Pal4, Pal7 and Pal6 role the periodic palindrome digit integrator is valid and unique. The Pal4 phase motifs cycle
```
[9,0,9]     [13,10,13]  [8,2,8]     [11,14,11]
[9,18,9]    [5,8,5]     [10,16,10]  [7,4,7]
```
then return to `[9,0,9]`. The entire 56-clock body has 24 genuine growth flags, including exact carry waveforms at every phase. These are local flags prescribed by the exterior; the body alone does not generate the exterior head calendar.

## True center

Choose an original width (L_0\equiv0) or (3\pmod6) relative to the stated absolute body phase. The initial q motif is reflected around the actual axis ((L_0-1)/2). A periodic reflected raw word has opposing low/high emitted digit paths reflected about that axis: F preserves the axis, G shifts it by (1/2), precisely the true width change. At time (t), the width (L_t=L_0+\sum_{j<t}g_j) thus gives the correct reflection for the motif. At each palindrome role the period-three equation (q_i=p_i+p_{i-1}) has unique solution; reflection shifts its axis by (-1/2), so an odd original width has true central raw value (2p_{m-1}).

The checker directly tests each centered physical transition rather than relying on an approximate boundary. At cut (i=\lfloor L_t/2\rfloor), take the incoming low carry, required outgoing high carry, and previous high emitted digit from the periodic path. Normalize the actual remaining empty/even central raw singleton, verify outgoing carry, append the saved delay only on G, and compare the resulting full reflected middle against the next motif. 112 checks cover both true parities and all 56 clocks. Since period3 and width parity repeat and the total paired width increases by12, the center stays on the exact phase for arbitrarily many repetitions *if the exterior supports the calendar and ports*.

Run `node check.js` for all 56 raw, digit, carry and pal-role rows. Immutable blob `272ab61cf9440c88ab3f29c772a813286e991760`, independently replayed. No compatible exterior or Lychrel seed is claimed.
