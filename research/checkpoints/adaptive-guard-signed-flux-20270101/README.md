# Adaptive guard-controlled signed carry flux (2027-01-01)

Status: exact identities and safety characterization; NO all-time decimal Lychrel witness. The calendar here is the actual output width change, not a freely chosen sequence. No cap-grid search, and no claimed closure of #962's recovery.

Let L be the true decimal width of a positive integer, d_i its units-first digits, q_i=d_i+d_(L-1-i). Normalize e_i=q_i+c_i-10c_(i+1), c_0=0, c_(i+1)=floor((q_i+c_i)/10), g=c_L. If g=1 append e_L=1; the new width is L+g. Let p_i=e_i+e_(L+g-1-i). For 0<=i<L define
u_i=c_(i+1)+c_(L-i), h_i=c_(i+1)-c_(L-i), r_i=2q_i-9u_i.
Extend these three sequences by zero outside the source interval. h is antisymmetric, u,r symmetric. h_i!=0 implies q_i=9 because every other pair sum fixes its outgoing carry independent of incoming carry.

## Exact global signed-flux identities

F (g=0), for all 0<=i<L:
  2p_i=2r_i+u_(i-1)-2u_i+u_(i+1)+h_(i-1)-h_(i+1).

G (g=1), for all 0<=i<=L:
  2p_i=r_i+r_(i-1)+11(h_(i-1)-h_i).

Proof: expand p_i as the sum of its two normalized digits. For F the incoming carry sum is (u_(i-1)+h_(i-1)+u_(i+1)-h_(i+1))/2, and the outgoing sum is u_i. At either exterior edge c_0=c_L=0, so zero extension is exact. For G at an interior i the two raw sums are q_i,q_(i-1); substitute the four carries from u,h. At i=0 the right side equals 2q_0-9u_0-11h_0 = 2(q_0-10c_1+c_L)=2(e_0+1), and symmetry handles i=L. Thus even the special guard-9 growth uses the same formula, including the true extra leading digit and true center.

With Q,U,H,R,P the corresponding coefficient polynomials:
  F: 2P=2R+(X+X^(-1)-2)U+(X-X^(-1))H
  G: 2P=(1+X)R+11(X-1)H.
In G, 2P=(1+X)R modulo 11, irrespective of opposed carries. In particular the signed debt cannot be omitted from exact integer recoding.

## Complete bad-step classification

F output is palindromic iff all q_i<=9. If palindromic, comparing opposite e_i implies c_i-10c_(i+1)=c_(L-1-i)-10c_(L-i). The binary carry pair is unique, so the carries are period two; c_0=c_L=0 and c_1=c_L (from i=0) force all zero. Conversely all q_i<=9 produce no carries and a palindrome.

G output is palindromic iff q_0=11 and all q_i belong to {0,11}. For the proof, let D_i=sum_(j=0)^(i-1) h_j and
  E_i=q_i-10c_(i+1)-c_(L-i)-9D_i.
Direct telescoping yields E_i=sum_(j=0)^i (e_j-e_(L-j)), including i=0. Hence a growth palindrome has E_i=0 throughout. If h_i!=0, q_i=9 and u_i=1, contradicting E_i=0 modulo 9. Thus h=0 and D=0, so q_i=11c_(i+1); the units digit equals the leading 1 exactly when q_0=11. Conversely those conditions give E=0 and palindrome. (For L=1 the same formulas apply.) This is a derived safety test, not a novelty claim about the underlying known bad-word characterization.

In particular every growth step except guard 11 is safe. A flat step with an actual internal carry is safe even if the outer top carry t=0. For growth, any opposed neutral symbol h_i!=0 certifies safety. These tests use the actual full payload and require no padded-center assumption.

## Adaptive seam bookkeeping and obstruction

On a maximal internal q=9 run between nonneutral low (<=8) and high (>=10) ports, opposing incoming carries give |h|=1 throughout. F preserves every internal run symbol q'=9. G preserves every adjacent pair of internal neutral symbols as q'=9, shortening its guaranteed stock by one. At a low-to-high seam with endpoint sums a<=8 and b>=10, G changes the two boundary outputs to a+10 and b-10, respectively (when at least one neutral symbol separates them), reversing the ports. Their sum is preserved. At a zero-length contact with a+b=18, G creates q'=9, but opposed ports on that new symbol are not guaranteed. F extends the neutral word by one at each side when a=4,b=14 and the two exterior incoming carry bits have values 0 on the low side and 1 on the high side; this gives 2*4+1=9 and 2*14-20+1=9. The statement about extension refers to neutral symbols, not automatically renewed opposed ports.

Therefore complementary interface values can regenerate neutral stock under adaptive schedules, but this does not control reentry or prove the stock is nondepleting. The global obstruction is that future port types depend on adjacent full-payload amplitudes; a count of neutral symbols alone is insufficient. The exact identities permit tracking multiple seams without assuming fixed GF or #962's nine-clock macro. An actual closed family must prove birth of opposed stock (not just q=9), or another full-payload safety certificate, at every depletion event. No such family has been obtained here.

Literal Python audit on 102,999 positive integers: 46,437 F and 56,562 G, including 3,000 deterministic random seeds up to width 109; checked literal n+reverse(n), true output width, both flux identities, telescoped debt and complete palindrome classification. This is supporting finite verification of general algebraic proofs, not an infinite orbit certificate. No Lean 4.19 executable available in this environment; no Lean kernel-check claim.
