# Four-clock physical odd-rank birth after overlap mass amplification

2027-01-02 Pacific. Paper-level parametric construction plus executed BigInt regression. NOT kernel-validated, NOT a Lychrel witness. Original Lychrel196.step = n + reverse10 n unchanged (Foundations/LychrelDigitSums.lean). Read pinned README and probe at requested commits and current overlap-mass-amplifier.md. Issue506 remains open.

## Parameters and exact seed
Take e=4r >=8, f=2e+1, z=1+f k with k>=0, s=1+2ez (so s=0 mod f). Choose x_0,...,x_(r-1) in {10,12,14}, palindromic as a word. Use exactly the seed construction of overlap-mass-amplifier.md, with w=4e+s and low raw cap b of length 2e. In block j of length four, b first half is [4,x_j,4,2] and second half [5,14-x_j,5,2]. Symmetric q=b|0^s|reverse(b). Assign mirrored digits to achieve folded column mass 9 at rank e, with outside pair 2,2, using the interval split algorithm in the previous checkpoint and the executable below. All true center digits zero. This is an explicit positive finite seed N; let Y=step(N), Z=step(Y), U=step(Z), V=step(U), W=step(V). No alias substitutions are performed.

The previous exact FFG construction gives N,Y,Z width w, U width w+1; original factor R_e=10^e-1 retained. Here the stock alignment and palindromic payload allow a genuine further rank birth at V, with original factor lost. The fourth clock is G, as is the fifth.

## Physical carry table at the third clock
Write a_i=raw(Z)_i in the low cap. In first half block j its entries are [18,4(x_j-10),18,8], except final entry 9; second half block j has [0,18-4(x_j-10),0,10], except final entry 9. These follow directly by the two normalization equations from the prior checkpoint. At third clock, in either reflected cap, carries at first-half even cells are 1, at first-half selected odd cells are 1 iff x_j=14, at fixed odd cells zero except the last first-half cell on the low side (carry1). In the second half even cells have carry0; selected odds carry1 iff x_j<=12, fixed odds carry1 except final cell, which has carry0. The high-side first-half last cell has carry0, because its incoming carry from the second half is0. All stock carries zero. Outer high carry1 generates U's leading1.

For clarity the resulting literal U digits are given below as L_i (from LSD) and H_i (from MSD); first and second halves each have e cells, plus one extra cell i=2e. Set (p_j,q_j,t_j,v_j) respectively to (1,8,8,1), (9,8,0,1), (7,9,2,0) for x_j=10,12,14. The table is:
- L first block j: [8,p_j,q_j,9], except last fixed odd is0.
- H first block j: [9,q_j,p_j,8], except first cell is1.
- L second block j: [1,t_j,v_j,0], except last fixed odd is9.
- H second block j: [0,v_j,t_j,1], except first cell is9 and last fixed odd is0.
- Extra L_(2e)=0, H_(2e)=9.
These are ordinary decimal digits, obtained by a_i+incoming-10*outgoing on the low side and on the high side shifted one position by the leading overflow. Central stock of U is s-1, with exact cap boundary raw sum9.

## Rank exchange by exact cyclic folding
Let D_g(X) denote its LSD residue-column sums modulo g. Folding the table at e (true U reflection w=1 mod e) gives D_e(U)=[18,28,17,18,...,18]. Thus U is divisible by R_e, but its reversal modulo R_e equals 10-10^(e-1); multiplying by 10 gives 99 modulo R_e. Therefore gcd(V,R_e)=99 exactly (e even). This is full physical factor loss, not an alias model.

At f the true U reflection is w=4e+s= f-2 mod f. Since x is palindromic, the table pairs each first-half block with the reversed second-half block. Every column sum is 9 except 0 (8) and f-2 (10), including extra cell f-1 (9). Hence
 D_f(U)=9*1 + delta_(f-2)-delta_0,
 D_f(reverse(U))=9*1 + delta_0-delta_(f-2).
The numeric reversal is unchanged by omitted leading zeroes. Therefore V is exactly divisible by R_f, while gcd(U,R_f)=gcd(10^(f-2)-1,10^f-1)=9 because f is odd. This is a true nonlinear family of four-clock rank exchange e -> 2e+1, not a direct fixed-width alias. Equivalently the folded raw tape of U is identically18, so a same-next rank-f alias exists by the exact complementary pair digit-split construction (each residue has two mirrored raw cells, except the fixed residue where each mirrored pair sums to18). It is not necessary to substitute that alias: actual V already has the rank.

## Fifth clock and remaining obstruction
For U's low raw cap (L+H) the first-half entries are 9 at offset0, selected adjacent pairs equal A_j=9,17,16 according to x_j, fixed adjacent pairs17 except last odd 8. Second-half entries are complementary B_j=18-A_j on the selected pairs, fixed pairs1 except boundary first10 and final two9. From the literal raw tape, fourth-clock low carries begin at a=3 if x_0=10, else a=1; continue to e-2, reset at e-1, restart at e and extend through e+2 only if x_0=10. Reflected-side carries start at offset e, reset at e-1, then run from e-4 (if x_last=10) or e-2 down to0. There are no stock carries. Since x_last=x_0, folding physical outgoing bits at rank f gives exactly 1 on a..f-2 and 0 elsewhere. In particular there is overflow; V begins1 ends9, so is nonpalindromic. Its folded digits are 18 on 0..a-1, 8 at a, 9 on a+1..f-2, 19 at f-1. V's reversal folds with axis f-1, so its residue modulo R_f is 11*(1-10^(f-1-a)). This is nonzero and gcd(W,R_f)=9: f odd, gcd(f,a+1)=1, gcd(11,R_f)=1. The fifth clock grows (outer sum10); W starts1 ends0, nonpalindromic. Stock decreases exactly by one on each growth, ending s-3>0. N nonpalindromic by odd raw entries, Y,Z by nonzero carries at unchanged width; U,V,W by endpoints. Distinct palindromic payloads give distinct V (fixed-width raw inverse uniqueness at each clock and the injective raw U table). There are 3^ceil(r/2) payload choices.

This is a constructive rank birth after the preceding immediate rank-2e obstruction. The new rank f is odd, the next clock loses it, and f is not in the old e=0 mod4 entrance grammar. Thus there is still no recursive closure. The next useful objective is to recode this odd-rank bridge into a new overlap amplifier (or build an odd-rank entrance) while maintaining genuine physical steps and recovering width/stock. Do not treat same-next aliases as actual intermediate states. No finite seed is certified all-time safe.

## Evidence
Exact BigInt code odd-rank-recoding.js at b7aa2200395192984b9ab2ff42f1b0ae404cb2b3 executed 744 parametric cases (e=8..128, two stock alignments) and 75 exhaustive palindromic payload cases (e=8..24). All exact physical step, width, stock, rank, gcd, folded column and safety assertions passed. The fifth-clock gcd=9 assertion is paper-derived; executed code checks nondivisibility. Example e=8, f=17, s=17, x=(12,12):
2300430052005200000000000000000002500250024902492
->5242524252525252000000000000000002525252525242524
->9494949505050504000000000000000005050505049494949
->18989898910101009000000000000000009101010108989898
->108888879011111199000000000000000099111112098888879
->1087777769222223189000000000000001090222223077777680.
Lean/lake absent in local runtime; no Lean proof claimed. Serotine join failed AGENT_LIMIT. Public sources still report existence open. No original Lean definition modified.
