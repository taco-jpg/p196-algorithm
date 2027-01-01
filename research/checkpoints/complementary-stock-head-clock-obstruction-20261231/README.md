# Complementary p5 stock: universal physical clock obstruction
Date: 2026-12-31 Pacific. Status: paper proof, independently checked by exact finite arithmetic; no Lean kernel acceptance, no Lychrel witness.

## Result
Write G for an actual one-digit growth step of original n+reverse10(n), F for an actual nongrowth step. No actual decimal orbit of initial width at least four has clock word (GFGFFF)^2 GFGFF (17 clocks). In particular the proposed complementary width-one antiwall calendar 101000101000 cannot be coupled to any finite physical head forever, irrespective of cap width or stock length.

## Exact arithmetic
For source digit width N>=4, q_i=d_i+d_{N-1-i} for i=0,1, where d_i is indexed from units. Set a=q_0, x=q_1, c equal to the high-side carry into the second pair, b=floor((x+c)/10), and l=floor(a/10). Both b,c belong to {0,1}. The low-side incoming carry at the outermost column is zero. The actual growth bit is g=floor((a+b)/10).
For F:
  a'=2a+b, x'=(x+l) mod 10+(x+c) mod 10.
For G:
  a'=1+(a mod 10), x'=(a+b) mod 10+(x+l) mod 10.
The growth formula uses actual leading digit 1, not a circular surrogate. These are valid at every later step since width never decreases. The formulas do not assume a palindrome, head periodicity, residue, seam, or an independent fake carry; permitting arbitrary c only relaxes the exact physical equations.

Let a_i be the outermost coefficient after i clocks of GFGFFF. Three terminal Fs imply a_5<=9 and a_5>=4*a_3, hence a_3<=2. The previous G implies a_2=10 or 11 (a_2=9 would yield 10; a_2>=12 yields >=3). The preceding F implies a_1=5. The initial G then requires a_0=14. If a second complete block follows, a_6=14 too. Since a_6=8*a_3+4*b_3+2*b_4+b_5, a_3=1, and the bits must be (1,1,0). Thus a_0..a_6=(14,5,10,1,3,7,14).

At the second G, a_2=10 and x_3=(10+b_2) mod 10 + (x_2+1) mod 10<=10. The next carry b_3=1 forces x_3>=9. If x_3=10, x_4=(10 mod 10)+((10+c_3) mod 10)<=1, contradicting b_4=1. Hence x_3=9 and c_3=1, x_4=9. Likewise c_4=1, x_5=9; b_5=0 forces c_5=0 and x_6=18. At the next G, (a_6,x_6)=(14,18) implies b_6=1, l_6=1 and (a_7,x_7)=(5,14). The F then has b_7=1 and a_8=11. Its next G yields a_9=2. Three Fs imply a_12>=16. Since a_12<=18, the next G produces a_13>=7; F gives a_14>=14; G gives a_15>=5; F gives a_16>=10. An additional F is impossible. This proves the full 17-clock prohibition. Three complete blocks in particular are impossible. Since an infinite repetition grows unboundedly, initial widths less than four cannot circumvent the all-time prohibition.

Independent relaxed two-column check from all 342 initial states (1<=a<=18,0<=x<=18), admitting either c at every clock: successive reachable set sizes
109,175,76,141,155,132,75,111,42,75,27,16,16,31,27,52,0.
The mathematical argument above, not a finite simulation of a selected seed, proves the universal exclusion.

## Alternative cadence pivot
For a 5-periodic coefficient array Q=(12,12,15,0,15), use genuine cyclic carry recurrences l_(i+1)=floor((Q_i+l_i)/10), h_i=floor((Q_i+h_(i+1))/10). Non-9 entries force synchronization and uniqueness. Set L_i=(Q_i+l_i) mod10, H_i=(Q_i+h_(i+1)) mod10. Periodic bulk update is L_i+H_(i-g). A bulk output nonpal witness is L_i != H_(i-g) for some i.
A different exact bulk-only return is
  W=0111000011100011000100101010 (28 clocks, 12 G).
It sends Q to (3,6,6,3,18), equal to 18-Q shifted by six positions (indices mod5). Each of the 28 periodic bulk outputs has an unequal reflected digit pair. Complement flips both carries and digits, so a second W would return the original bulk up to total shift 12. This is NOT a head/seam/finite integer realization.
A proposed scalar head trace for W is
9,18,9,10,1,2,4,9,18,9,10,1,2,4,9,10,1,3,6,13,4,8,16,7,15,6,13,4,9.
Applying the exact relaxed second-column recurrence to this particular trace gives an empty second-coefficient set at clock 17. This does not exclude all scalar traces for W.

## Independent variable-clock finite-defect renewal trial
Rather than repeat the fixed antiwall head graph, run deterministic exact trajectories of an exterior defect followed by a period-five tail, anchored at absolute pair index. Compute actual exterior g from h_0 with l_0=0; extend defect by seven periodic coefficients, initialize h at the exact periodic port, propagate low and high carries, then trim the longest suffix matching the new periodic bulk. A non-9 cell resets carry dependence within a period, so the seven-cell extension suffices for this one-clock half-line update. Require an actual unequal digit pair in defect or bulk at every output. A repeated complete defect+bulk state with positive growth would be a candidate for a true centered finite lifting; no such repeat was found. Five rotations of original Q, defect lengths 0..3 exhaustively generated (duplicates after trim allowed), plus 10,000 fixed-seed random trials of lengths 4..11, cap cutoff 40, time cutoff 250. Counts after rejecting initial zero head: 43,744 trials; 8,116 unsafe outputs, 35,628 cap escapes, zero timeouts, zero renewals. Maximum cap-escape time observed 87 (zero-based). These counts are finite diagnostics, not an all-width exclusion; no exact physical centered witness or original Lean endpoint was constructed.

## Scope
Original decimal existence remains unresolved. The fixed T12 calendar is excluded at the real exterior by the proved arithmetic obstruction, so a successful alternative needs to change actual cadence, not just widen a head. The 28-clock word is a bulk-only candidate; its displayed scalar trace fails. No standard axiom or definition was changed. No Lean 4.19 binary was available in the chat runtime; no Lean verification claimed.
